module
public import DCH.Unified.Merger.DisjointCoreWindow.WindowSlots
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open MergerBands

def distribute : Step 54 10 := .seqList [.read 0 1 36,.copy 0 18,.read 0 3 0]
def siteBank : Routine 54 10 := .seq 3 (distribute.toRoutine 3) guardBank

def leftStore {m n : ℕ} (s : Store (m+n) 10) : Store m 10 := s.base (R:=m) (K:=n)
def rightStore {m n : ℕ} (s : Store (m+n) 10) : Store n 10 := ⟨s.extra (R:=m) (K:=n),s.heap⟩

theorem joinStores {m n : ℕ} (s : Store (m+n) 10) :
    Banks.store (leftStore (m:=m) (n:=n) s).reg (rightStore (m:=m) (n:=n) s).reg s.heap = s :=
  Store.extend_base s

@[simp] theorem leftStore_join {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Heap) :
    leftStore (m:=m) (n:=n) (Banks.store a b h) = ⟨a,h⟩ := Store.base_extend ..

@[simp] theorem rightStore_join {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Heap) :
    rightStore (m:=m) (n:=n) (Banks.store a b h) = ⟨b,h⟩ := by
  unfold rightStore
  congr 1
  funext i
  exact Banks.right_reg a b h i

theorem splitThree (s : Store 54 10) :
    ∃ l m r, threeBanks l m r = s ∧ l.reg 0 = s.reg 0 ∧ m.reg 0 = s.reg 18 ∧
      r.reg 0 = s.reg 36 ∧ l.heap = s.heap := by
  let a := leftStore (m:=36) (n:=18) s
  let b := rightStore (m:=36) (n:=18) s
  let l := leftStore (m:=18) (n:=18) a
  let m := rightStore (m:=18) (n:=18) a
  refine ⟨l,m,b,?_,rfl,rfl,rfl,rfl⟩
  have eq : Banks.store l.reg m.reg l.heap = a := joinStores (m:=18) (n:=18) a
  rw [threeBanks,eq]
  exact joinStores (m:=36) (n:=18) s

structure AffectedRead (x : Data) (lo v hi : Loc) (tab : IncidentTable) (t : Store 54 10) : Prop where
  words : siteResults t = slotValues (tab lo) (wingHits x false lo) ++
    slotValues (tab v) (shortcutHits x v) ++ slotValues (tab hi) (wingHits x true hi)
  window : ∀ i, Word.ptr i ∈ windowResults t ↔ wingAffected x false lo i ∨ affected x v i ∨ wingAffected x true hi i

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {lo hi : Loc}
  {a : Anchors} {b : Bool}

theorem siteBank_runs {s : Store 54 10} (live : LiveGraph x r h g tab)
    (part : Split s.heap g f) (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ t, siteBank.Runs s t 178 s.size ∧ t.heap = s.heap ∧ AffectedRead x lo a.pivot hi tab t := by
  obtain ⟨pre,post,e⟩ := n.span
  have ml : lo ∈ x.all := inAll (b:=b) (by simp [e])
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [e])
  have mh : hi ∈ x.all := inAll (b:=b) (by simp [e])
  have lk := part.read (live.placed.loc _ (List.mem_toFinset.mpr mp) _ rd.loc)
  let u := ((s.put 36 a.hiLoc).put 18 (s.reg 0)).put 0 a.loLoc
  have ev : distribute.exec s = some u := by
    simp +decide [distribute,Step.exec,Step.seqList,Store.put,cur,lk,pinned,Anchors.row,locRow,u]
  have first : (distribute.toRoutine 3).Runs s u 5 s.size := (Step.sound _ _ ev).1
  obtain ⟨l,m,w,eq,left,center,right,hp⟩ := splitThree u
  have sp : Split l.heap g f := by rw [hp];exact part
  obtain ⟨t,go,keep,words⟩ := guardBank_runs live sp
    (left.trans n.lo) (center.trans cur) (right.trans n.hi) (d:=b) (by simp [e]) mp (by simp [e])
  rw [eq,Store.size,hp] at go
  exact ⟨t,(Routine.seq_runs 3 first go).mono le_rfl (max_le le_rfl le_rfl),
    keep.trans hp,words,window_exact live ml mp mh words⟩

end DCH.Unified.Merger.DisjointCoreWindow
