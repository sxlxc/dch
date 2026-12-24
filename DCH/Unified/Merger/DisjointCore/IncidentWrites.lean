module
public import DCH.Unified.Merger.DisjointCore.IncidentRows
public import DCH.Unified.Merger.DisjointCore.BuildOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

/-- Incident routines dereference field 6 and leave the shortcut encoding untouched. -/
structure RoutedLoc (h : Heap) (v : Loc) (i : IncidentRec) : Prop where
  loc : ∃ r, h.lookup v.addr = some r ∧ r 6 = .ptr i.addr ∧
    (r 7 = optPtr v.shortcut ∨ r 7 = .scalar 1)
  record : h.lookup i.addr = some (incidentRow i)

theorem IndexedLoc.routed {h : Heap} {v : Loc} {i : IncidentRec} (a : IndexedLoc h v i) :
    RoutedLoc h v i := by
  obtain ⟨⟨_,lk,p,c⟩,r⟩ := a
  exact ⟨⟨_,lk,p,.inl c⟩,r⟩

structure OwnerPath (h : Heap) (v : Loc) (i : IncidentRec) : Prop extends RoutedLoc h v i where
  node : ∃ r, h.lookup v.node = some r ∧ r 7 = .ptr v.addr

def ownerPaths : Micro := .seqList [
  .read 5 0 1,.read 5 1 2,.read 5 2 3,.read 5 3 4,
  .read 1 7 1,.read 2 7 2,.read 3 7 3,.read 4 7 4,
  .read 1 6 1,.read 2 6 2,.read 3 6 3,.read 4 6 4]

def ownerWrites : Micro := .seqList [.write 1 0 5,.write 2 1 5,.write 3 2 5,.write 4 3 5]

def writeOwnerSlots := Step.seq ownerPaths ownerWrites

def setOwners (h : Heap) (a b c d : IncidentRec) (o : OwnerRec) :=
  let w := Word.ptr o.addr
  updField (updField (updField (updField h (some a.addr) 0 w) (some b.addr) 1 w)
    (some c.addr) 2 w) (some d.addr) 3 w

variable {s : Mem} {a b c d : IncidentRec} {o : OwnerRec}

theorem ownerPaths_exec {z} (cur : s.reg 5 = .ptr o.addr)
    (lk : s.heap.lookup o.addr = some (ownerRow o z))
    (l : OwnerPath s.heap o.left a) (r : OwnerPath s.heap o.right b)
    (u : OwnerPath s.heap o.leftSrc c) (v : OwnerPath s.heap o.rightSrc d) :
    ∃ t, ownerPaths.exec s = some t ∧ t.heap = s.heap ∧ t.reg 5 = .ptr o.addr ∧
      t.reg 1 = .ptr a.addr ∧ t.reg 2 = .ptr b.addr ∧
      t.reg 3 = .ptr c.addr ∧ t.reg 4 = .ptr d.addr ∧
      t.reg 0 = s.reg 0 ∧ t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 ∧ t.reg 15 = s.reg 15 := by
  obtain ⟨_,hl,el⟩ := l.node
  obtain ⟨_,hr,er⟩ := r.node
  obtain ⟨_,hu,eu⟩ := u.node
  obtain ⟨_,hv,ev⟩ := v.node
  obtain ⟨_,la,na,_⟩ := l.loc
  obtain ⟨_,lb,nb,_⟩ := r.loc
  obtain ⟨_,lc,nc,_⟩ := u.loc
  obtain ⟨_,ld,nd,_⟩ := v.loc
  simp +decide [ownerPaths,Step.seqList,Step.exec,Store.put,cur,lk,ownerRow,hl,el,hr,er,hu,eu,
    hv,ev,la,na,lb,nb,lc,nc,ld,nd]

theorem write_exec {i : Fin 16} {k : ℕ} {j : Fin 10} (base : s.reg i = .ptr k)
    (ptr : s.reg 5 = .ptr o.addr) (m : k ∈ s.heap.keys) :
    (Step.write i j 5).exec s = some {s with heap := updField s.heap (some k) j (.ptr o.addr)} := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  simp [Step.exec,base,ptr,updField,lk]

/-- Gather all four destinations before writing. A source and a contact
can be the same locator, so the four writes need no apartness premise. -/
theorem writeOwnerSlots_runs {z} (cur : s.reg 5 = .ptr o.addr)
    (lk : s.heap.lookup o.addr = some (ownerRow o z))
    (l : OwnerPath s.heap o.left a) (r : OwnerPath s.heap o.right b)
    (u : OwnerPath s.heap o.leftSrc c) (v : OwnerPath s.heap o.rightSrc d) :
    ∃ t, (writeOwnerSlots.toRoutine 9).Runs s t 31 s.size ∧
      t.heap = setOwners s.heap a b c d o ∧ t.heap.keys = s.heap.keys ∧
      t.reg 0 = s.reg 0 ∧ t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 ∧ t.reg 15 = s.reg 15 := by
  obtain ⟨t,go,h,at_,la,lb,lc,ld,keep⟩ := ownerPaths_exec cur lk l r u v
  let p := Word.ptr o.addr
  let w := {t with heap := updField t.heap (some a.addr) 0 p}
  let y := {w with heap := updField w.heap (some b.addr) 1 p}
  let q := {y with heap := updField y.heap (some c.addr) 2 p}
  let f := {q with heap := updField q.heap (some d.addr) 3 p}
  have keys {i} {row : Row} (e : s.heap.lookup i = some row) : i ∈ s.heap.keys :=
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some e)
  have run : writeOwnerSlots.exec s = some f := by
    rw [writeOwnerSlots,Step.exec,go,Option.bind_some]
    change (Step.seq (.write 1 0 5) (.seq (.write 2 1 5) (.seq (.write 3 2 5) (.write 4 3 5)))).exec t = _
    rw [Step.exec]
    rw [write_exec (j:=0) la at_ (h.symm ▸ keys l.record),Option.bind_some]
    rw [Step.exec,write_exec (s:=w) (i:=2) (j:=1) lb at_ (by simpa [w,h] using keys r.record),Option.bind_some]
    rw [Step.exec,write_exec (s:=y) (i:=3) (j:=2) lc at_ (by simpa [y,w,h] using keys u.record),Option.bind_some]
    exact write_exec (s:=q) (i:=4) (j:=3) ld at_ (by simpa [q,y,w,h] using keys v.record)
  exact ⟨f,(Step.sound _ _ run).1,by simp [f,q,y,w,p,h,setOwners],by simp [f,q,y,w,h],keep⟩

end DCH.Unified.Merger.DisjointCore
