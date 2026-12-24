module

public import DCH.Merger.SearchSpineRegistered
import Mathlib.Tactic

/-! Distribute constant-size data to the crossings in a replacement
packet. Only the public column is compared, and each record is consumed
once. Here the data consist of four pointers to source shells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links PointerMachine Physical Physical.BridgeCode.CertificateDifference
open FingerTree.Code Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {g : Store} {d e : Point} {ps qs : List Point}
  {heap : Storage} {vis : List (Point × Ref)}
  {α : Type} {old : Ref → α} {indices : Point → ℕ} {items : Point → α}

def assignRows (heap : Storage) (old : Ref → α) : List (Point × Ref) → List (ℕ × α) →
    TimeM ℕ (Ref → α)
  | [],_ => do TimeM.tick 2; pure old
  | _::_,[] => do TimeM.tick 2; pure old
  | (p,i)::tail,(j,data)::rest => do
    TimeM.tick 24
    if columnTest heap j p.1 then
      let out ← assignRows heap old tail rest
      pure (Function.update out i data)
    else assignRows heap old tail ((j,data)::rest)

def distribute (g : Store) (heap : Storage) (old : Ref → α) (xs : Tape) (rows : List (ℕ × α)) := do
  let vs ← addresses g xs
  assignRows heap old vs rows

def dataRows (indices : Point → ℕ) (items : Point → α) (ps : List Point) :=
  ps.map fun q => (indices q,items q)

def UpdatedAt (b : Point) (qs : List Point) (items : Point → α) (old out : Ref → α) :=
  ∀p,out (atGuard b p)=if p∈qs then items p else old (atGuard b p)

theorem assign_charge (rows : List (ℕ × α)) :
    (assignRows heap old vis rows).time≤24*vis.length+2 := by
  induction vis generalizing rows with
  | nil => exact le_rfl
  | cons z rest ih =>
    obtain ⟨p,ptr⟩ := z
    cases rows with
    | nil => simp [assignRows]
    | cons i tail =>
      have both := ih tail
      have skip := ih (i::tail)
      obtain ⟨j,x⟩ := i
      simp only [assignRows,TimeM.time_bind,TimeM.time_tick,List.length_cons]
      split
      · simp only [TimeM.time_bind,TimeM.time_pure]; omega
      · omega

theorem assign_correct (order : ps.Pairwise fun x y => x.1<y.1)
    (jobs : qs.Pairwise fun x y => x.1<y.1) (sub : qs⊆ps)
    (rows : ∀q∈qs,Column heap (indices q,q.1)) :
    UpdatedAt b qs items old (assignRows heap old (pointers b ps) (dataRows indices items qs)).ret := by
  induction ps generalizing qs with
  | nil =>
    obtain rfl := List.subset_nil.mp sub
    intro p
    simp [assignRows,pointers,dataRows]
  | cons p ps ih =>
    cases qs with
    | nil =>
      intro q
      simp [assignRows,pointers,dataRows]
    | cons q qs =>
      have on := column_test (x:=p.1) (rows q List.mem_cons_self)
      have tail := (List.pairwise_cons.mp order).2
      change UpdatedAt b (q::qs) items old (assignRows heap old ((p,atGuard b p)::pointers b ps)
        ((indices q,items q)::dataRows indices items qs)).ret
      rcases ordered_subset order jobs sub with ⟨eq,rfl,later⟩|⟨ne,later⟩
      · simp only [assignRows,TimeM.ret_bind,TimeM.ret_pure,on,decide_true,↓reduceIte]
        have after := ih tail (List.pairwise_cons.mp jobs).2 later (fun _ m => rows _ (.tail _ m))
        intro r
        by_cases same : r=q
        · subst r; simp
        have ne : atGuard b r≠atGuard b q := fun h => same (atGuard_inj h)
        simp only [Function.update_of_ne ne,after r,List.mem_cons,same,false_or]
      · simp only [assignRows,TimeM.ret_bind,on,decide_eq_true_eq,ne,↓reduceIte]
        exact ih tail jobs later rows

theorem distribute_exact (line : Line a b ys) (valid : Valid g ys) (sub : xs⊆ys)
    (cut : Line d e xs) (wide : d.1<e.1)
    (jobs : qs.Pairwise fun x y => x.1<y.1) (inside : qs⊆stops d xs)
    (rows : ∀q∈qs,Column heap (indices q,q.1)) :
    let call := distribute g heap old xs (dataRows indices items qs)
    UpdatedAt b qs items old call.ret ∧ call.time≤32*xs.length+33 := by
  obtain ⟨pos,bill⟩ := addresses_exact line valid sub cut wide
  simp only [distribute,TimeM.ret_bind,TimeM.time_bind,pos,bill]
  refine ⟨assign_correct (ordered_stops cut) jobs inside rows,?_⟩
  have fees := assign_charge (heap:=heap) (old:=old)
    (vis:=pointers b (stops d xs)) (dataRows indices items qs)
  simp only [pointers,stops,List.length_map,List.length_cons] at fees
  unfold pointers stops
  omega

end Spine
end DCH.Merger.ReversePatch
