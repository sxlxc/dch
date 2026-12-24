module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanCell
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open scoped Classical

/-- A historical reverse cell already has its two equality descriptors.
Read the two vertex addresses before repurposing the empty header. -/
def reuse : Step R_tp 10 := .seqList [
  .read (port 0) 9 (port 1),.read (port 0) 2 (port 2),.read (port 0) 3 (port 3),
  .read (port 2) 4 (port 4),.read (port 3) 4 (port 5),
  .write (port 0) 0 (port 4),.write (port 0) 1 (slot (arg 3)),.write (port 0) 4 (port 5),
  .write (port 0) 5 (slot (arg 9)),.write (port 0) 6 (slot (arg 9)),.write (port 0) 7 (port 2),
  .write (port 0) 8 (slot (arg 9)),.write (port 0) 9 (slot (arg 9)),
  .copy (port 0) (slot (arg 3)),.copy (port 1) (port 0)]

def reuseRoutine := reuse.toRoutine (port 27)

def existing (z : SiteData) := Contact.whole z.lo z.hi z.addr

variable {s : State} {z : SiteData} {p q l r w u v : Word}

theorem reuse_runs (head : s.reg (port 0) = .ptr z.addr) (nil : saved s (arg 9) = .nil)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (lo : s.heap.lookup z.lo.addr = some (boundRow z.lo u))
    (hi : s.heap.lookup z.hi.addr = some (boundRow z.hi v)) :
    ∃ t, reuseRoutine.Runs s t 29 s.size ∧ Hardware.Audited reuseRoutine s t 29 s.size ∧
      t.reg (port 0) = w ∧ saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      t.heap = s.heap.insert z.addr ((existing z).raw (saved s (arg 3))) := by
  let a := ((s.put (port 1) w).put (port 2) (.ptr z.lo.addr)).put (port 3) (.ptr z.hi.addr)
  let b := (a.put (port 4) (.ptr z.lo.vertex.addr)).put (port 5) (.ptr z.hi.vertex.addr)
  let c := (b.put (slot (arg 3)) (.ptr z.addr)).put (port 0) w
  let t : State := ⟨c.reg,s.heap.insert z.addr ((existing z).raw (saved s (arg 3)))⟩
  have go : reuseRoutine.Runs s t 29 s.size := by
    apply (Step.sound _ _ ?_).1
    rw [reg_saved] at nil
    simp +decide [reuse,Step.seqList,Step.exec,Store.put,head,rd,lo,hi,t,c,b,a,siteRow,
      boundRow,nil,reg_saved]
    congr 1
    funext i;fin_cases i <;> rfl
  refine ⟨t,go,Hardware.audited go,by simp [t,c,Store.put],?_,rfl⟩
  funext i
  by_cases eq : i = arg 3
  · subst i;simp [reg_saved,t,c,Store.put,apart]
  simp only [reg_saved,t,c,b,a,Store.put,Function.update_of_ne eq,
    Function.update_of_ne (slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]

variable {base : Heap} {tail : List SiteData} {S T : Finset Point} {H : Finset Shortcut}

/-- Only the raw descriptors are needed to put a reverse cell on the stack.
Its geometric interpretation can change during the edit. -/
structure Pushed (h g : Heap) (before after : Word) (z : SiteData) : Prop where
  top : after = .ptr z.addr
  frame : g = (h.erase z.addr).insert z.addr ((existing z).raw before)
  diff : z.addr ≠ z.lo.addr

theorem Pushed.whole {h g : Heap} {v w : Word} (a : Pushed h g v w z)
    (e f : EdgeEquality S T H) :
    ReverseBatch g w [.reversed (.equality e) (.equality f)]
      (h.erase z.addr) v (some (e,f,existing z)) := by
  rw [a.top,a.frame]
  exact .whole (j:=existing z) Finmap.notMem_erase_self a.diff

theorem reuse_raw (head : s.reg (port 0) = .ptr z.addr) (nil : saved s (arg 9) = .nil)
    (rows : Worklist s.heap (z::tail)) (live : Region s.heap base (z.ids ++ tail.flatMap SiteData.ids))
    :
    ∃ t, reuseRoutine.Runs s t 29 s.size ∧ Hardware.Audited reuseRoutine s t 29 s.size ∧
      t.reg (port 0) = front (tail.map SiteData.addr) ∧ Worklist t.heap tail ∧ z.addr ∈ t.heap ∧
      saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      (∀ i, i ≠ z.addr → t.heap.lookup i = s.heap.lookup i) ∧
      Region (s.heap.erase z.addr) base (payloadRows z ++ tail.flatMap SiteData.ids) ∧
      Pushed s.heap t.heap (saved s (arg 3)) (saved t (arg 3)) z := by
  obtain ⟨⟨_,_,_,_,_,_,read,lo,hi⟩,more⟩ := rows
  obtain ⟨t,go,audit,next,bank,hp⟩ := reuse_runs head nil read lo hi
  rw [site_parts,List.cons_append] at live
  have away := (List.nodup_cons.mp live.unique).1
  have keep (i) (ne : i ≠ z.addr) : t.heap.lookup i = s.heap.lookup i := by
    rw [hp,Finmap.lookup_insert_of_ne _ ne]
  refine ⟨t,go,audit,next,Phase.worklist_move more (fun _ m _ lk =>
    (keep _ (fun eq => away (List.mem_append_right _ (eq ▸ m)))).trans lk),by rw [hp];simp,bank,keep,live.erase,?_⟩
  have eq : t.heap = (s.heap.erase z.addr).insert z.addr ((existing z).raw (saved s (arg 3))) := by
    rw [hp]
    apply Finmap.ext_lookup
    intro i
    by_cases ne : i = z.addr
    · rw [ne,Finmap.lookup_insert,Finmap.lookup_insert]
    rw [Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_erase_ne ne]
  rw [bank,Function.update_self]
  have diff : z.addr ≠ z.lo.addr := fun bad => away (List.mem_append_left _
    (List.mem_append_left _ (by rw [bad];simp [descriptors])))
  exact ⟨rfl,eq,diff⟩

theorem reuse_queue (head : s.reg (port 0) = .ptr z.addr) (nil : saved s (arg 9) = .nil)
    (rows : Worklist s.heap (z::tail)) (live : Region s.heap base (z.ids ++ tail.flatMap SiteData.ids))
    (e f : EdgeEquality S T H) :
    ∃ t, reuseRoutine.Runs s t 29 s.size ∧ Hardware.Audited reuseRoutine s t 29 s.size ∧
      t.reg (port 0) = front (tail.map SiteData.addr) ∧ Worklist t.heap tail ∧ z.addr ∈ t.heap ∧
      saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      (∀ i, i ≠ z.addr → t.heap.lookup i = s.heap.lookup i) ∧
      Region (s.heap.erase z.addr) base (payloadRows z ++ tail.flatMap SiteData.ids) ∧
      ReverseBatch t.heap (saved t (arg 3)) [.reversed (.equality e) (.equality f)]
        (s.heap.erase z.addr) (saved s (arg 3)) (some (e,f,existing z)) := by
  obtain ⟨t,go,audit,next,tail,hit,regs,keep,region,pushed⟩ := reuse_raw head nil rows live
  exact ⟨t,go,audit,next,tail,hit,regs,keep,region,pushed.whole e f⟩

end DCH.Unified.Merger.TwoPhaseEngine.Mixed
