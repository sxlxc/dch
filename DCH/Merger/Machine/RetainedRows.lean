module

public import DCH.Merger.Machine.RetireHandleRun
public import DCH.Merger.Machine.RebaseThread
import Mathlib.Tactic

/-! Replacing a single occurrence by the same geometric point changes
its caller base but keeps its physical shell. All coincident opposite
ownership and handle metadata survive collection of the transient input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Register
open scoped Classical

def guard (o : Option Cell) := o.map Cell.base

theorem renew_read (h : Storage) (old x : Cell) (other : Option Cell) (a : ℕ) (f : Fin 9) (packet : a≠x.addr)
    (base : Rebase.keepBase old x (guard other) ∨ a≠old.base) (shell : a≠old.addr ∨ f≠0) :
    FingerTree.Code.read (Rebase.renew h old x (guard other)) a f=FingerTree.Code.read h a f := by
  have field := read_set_other h old.addr 0 (.ptr x.base) a f shell
  by_cases keep : Rebase.keepBase old x (guard other)
  · simpa [Rebase.renew,keep,FingerTree.Code.read,Finmap.lookup_erase_ne packet] using field
  · simpa [Rebase.renew,keep,FingerTree.Code.read,Finmap.lookup_erase_ne packet,Finmap.lookup_erase_ne (base.resolve_left keep)] using field

theorem handle_read {h : Storage} {old x : Cell} {other : Option Cell} {a b : ℕ} {d : Bool}
    (prev : Fields h a b (owners d old other)) (data : Base h old) (apart : a≠old.addr) (space : a≠x.addr) (f : Fin 9) :
    FingerTree.Code.read (Rebase.renew h old x (guard other)) a f=FingerTree.Code.read h a f :=
  renew_read _ _ _ _ _ _ space (.inr (Retire.base_away prev data).symm) (.inl apart)

theorem renew_rows {h : Storage} {a b : ℕ} {old x : Cell} {d : Bool} {other : Option Cell}
    (prev : Valid h a old.point b (owners d old other)) (new_ : HasPayload h x) (same : x.point=old.point)
    (separate : a≠old.addr ∧ a≠x.addr ∧ old.addr≠x.addr)
    (opShell : ∀ y, other=some y → y.addr≠old.addr ∧ y.addr≠x.addr) :
    let o := owners d (Rebase.withBase old x) other
    let h' := Rebase.renew h old x (guard other)
    Fields h' a b o ∧ HasRows h' old.point o := by
  have left : (owners d old other).atSide d=some old := by cases d <;> rfl
  have oldData := (prev.rows d old left).2
  have kept := handle_read prev.toFields oldData.2 separate.1 separate.2.1
  have fields : Fields (Rebase.renew h old x (guard other)) a b (owners d (Rebase.withBase old x) other) := by
    refine ⟨(kept 0).trans prev.primary,fun side_ => (kept _).trans ?_⟩
    have h' := prev.shell side_
    cases d <;> cases side_ <;> exact h'
  have opData {y : Cell} (eq : other=some y) : y.point=old.point ∧ HasPayload h y := by
    apply prev.rows (!d) y
    cases d <;> simp [owners,Owners.atSide,eq]
  have protectBase {y : Cell} (eq : other=some y) : Rebase.keepBase old x (guard other) ∨ y.base≠old.base := by
    by_cases e : y.base=old.base
    · exact .inl (.inr (by simp [guard,eq,e]))
    · exact .inr e
  have coord (y : Cell) (br : Base h y) (pr : Rebase.keepBase old x (guard other) ∨ y.base≠old.base) :
      Base (Rebase.renew h old x (guard other)) y :=
    base_copy br (fun f _ => renew_read _ _ _ _ _ _ (base_not_shell br new_) pr (.inl (base_not_shell br oldData)))
  have newBase : Base (Rebase.renew h old x (guard other)) x := coord x new_.2 (by
    by_cases e : x.base=old.base
    · exact .inl (.inl e.symm)
    · exact .inr e)
  have live : old.addr∈h.keys := by
    obtain ⟨_,lk,_⟩ := fetch oldData.1
    exact Finmap.mem_of_lookup_eq_some lk
  have installed : FingerTree.Code.read (Rebase.renew h old x (guard other)) old.addr 0=some (.ptr x.base) := by
    have rd : FingerTree.Code.read (setField h old.addr 0 (.ptr x.base)) old.addr 0=some (.ptr x.base) := by simp [set_read live]
    by_cases keep : Rebase.keepBase old x (guard other) <;>
      simpa [Rebase.renew,keep,FingerTree.Code.read,Finmap.lookup_erase_ne separate.2.2,
        Finmap.lookup_erase_ne (base_not_shell oldData.2 oldData).symm] using rd
  refine ⟨fields,fun side_ y occ => ?_⟩
  by_cases e : side_=d
  · subst side_
    have eq : Rebase.withBase old x=y := by cases d <;> simpa [owners,Owners.atSide] using occ
    subst y
    exact ⟨rfl,installed,by simpa [Rebase.withBase,Base,same] using newBase⟩
  · have other_ : other=some y := by cases d <;> cases side_ <;> simp_all [owners,Owners.atSide]
    obtain ⟨pt,data⟩ := opData other_
    exact ⟨pt,(renew_read _ _ _ _ _ _ (opShell y other_).2 (.inr (base_not_shell oldData.2 data).symm)
      (.inl (opShell y other_).1)).trans data.1,coord y data.2 (protectBase other_)⟩

end DCH.Merger.Physical.SharedHandle.Retained
