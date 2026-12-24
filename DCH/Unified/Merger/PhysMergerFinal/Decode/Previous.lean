module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Tape
import Mathlib.Tactic

/-! Relink a previous reverse site as a cut record, preserving flags and
all payload rows. Field seven carries the self-pointer until fusion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}

open DCH.Unified.JoinDelete
def retain : Step R_tp 10 := .seqList [
  .read (port 0) 9 (port 1), .write (port 0) 0 (slot (arg 9)),
  .write (port 0) 1 (slot (arg 3)), .write (port 0) 7 (port 0),
  .write (port 0) 8 (slot (arg 9)), .write (port 0) 9 (slot (arg 9)),
  .copy (port 0) (slot (arg 3)), .copy (port 1) (port 0)]

def keepPrior : Machine := retain.toRoutine (port 27)

variable {l r w : Word}

theorem keepPrior_runs (head : s.reg (port 0) = .ptr z.addr) (nil : saved s (arg 9) = .nil)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    ∃ t, keepPrior.Runs s t 15 s.size ∧
      t.reg (port 0) = w ∧ saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      t.heap = s.heap.insert z.addr ((Signal.prior z).row (saved s (arg 3))) := by
  let t : State := ⟨(((s.put (port 1) w).put (slot (arg 3)) (.ptr z.addr)).put (port 0) w).reg,
    s.heap.insert z.addr ((Signal.prior z).row (saved s (arg 3)))⟩
  refine ⟨t,?_,by simp [t,Store.put],?_,rfl⟩
  · apply (Step.sound _ _ ?_).1
    rw [reg_saved] at nil
    simp +decide [retain,Step.seqList,Step.exec,Store.put,head,rd,t,siteRow,nil,reg_saved,Signal.row]
    congr 1
    funext i;fin_cases i <;> rfl
  funext i
  by_cases eq : i = arg 3
  · subst i;simp [reg_saved,t,Store.put,apart]
  simp only [reg_saved,t,Store.put,Function.update_of_ne eq,
    Function.update_of_ne (slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]

variable {tail : List SiteData}

theorem previous_runs
    (head : s.reg (port 0) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (rows : Worklist s.heap (z::tail)) (reg : Region s.heap base (z.ids ++ tail.flatMap SiteData.ids)) :
    ∃ t frame, keepPrior.Runs s t 15 s.size ∧
      t.reg (port 0) = front (tail.map SiteData.addr) ∧ Worklist t.heap tail ∧
      (∀ i ≠ z.addr, t.heap.lookup i = s.heap.lookup i) ∧
      saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      Region t.heap frame (tail.flatMap SiteData.ids) ∧ Region frame base z.ids ∧
      Segment frame (saved s (arg 3)) (saved t (arg 3)) [.prior z] z.ids := by
  obtain ⟨⟨_,_,_,_,_,_,rd,_⟩,more⟩ := rows
  obtain ⟨t,run,pos,bank,hp⟩ := keepPrior_runs head zero rd
  have same (i) (ne : i ≠ z.addr) : t.heap.lookup i = s.heap.lookup i := by
    rw [hp,Finmap.lookup_insert_of_ne _ ne]
  have mem : z.addr ∈ z.ids := by simp [site_parts]
  have grow : Region t.heap base (z.ids ++ tail.flatMap SiteData.ids) := by
    apply reg.update
    · ext i
      rw [Finmap.mem_keys,Finmap.mem_keys,hp,Finmap.mem_insert]
      exact ⟨fun h => h.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some rd) id,Or.inr⟩
    exact fun i m => same _ (fun eq => reg.free _ (List.mem_append_left _ mem) (eq ▸ m))
  obtain ⟨frame,rem,part⟩ := grow.move.partition
  have read : frame.lookup z.addr = some ((Signal.prior z).row (saved s (arg 3))) := by
    rw [projected rem _ ((part.domain _).mpr (.inl mem)),hp,Finmap.lookup_insert]
  exact ⟨t,frame,run,pos,Phase.worklist_move more (fun _ m _ lk => (same _
    (fun eq => (List.nodup_append.mp reg.unique).2.2 _ mem _ m eq.symm)).trans lk),
    same,bank,rem,part,⟨read,trivial⟩,by rw [bank,Function.update_self];rfl,
    by simp,by simpa [Signal.addr]⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
