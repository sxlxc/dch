module

public import DCH.Unified.Merger.PosState.TicketGeometry
public import DCH.Unified.Merger.PosState.Interface
public import DCH.Unified.Merger.GuardWindowBridge.Build
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open PerturbCmp PerturbBridge Filter

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned : Rows 10} {side : Bool} {p : Point} {L : List Point}

/-- An exposed occurrence takes one edit. An occurrence hidden by an equal
point first needs a one-cell priority change. The lowered flag then persists. -/
theorem PosRep.ticketGeometry (rep : PosRep d dir I loc phi owned)
    (edit : LegalReplace I side p L) (gone : p ∉ L) :
    let J := I.replace side p L
    ∀ᶠ t in levels, ∃ packet : List Point, packet.length = L.length ∧
      ((∃ q, TicketStep (evaluated t I) side q packet (evaluated t J)) ∨
       (∃ q v q', TicketStep (evaluated t I) false q [v] (painted t I {p}) ∧
         TicketStep (painted t I {p}) side q' packet (painted t J {p}))) := by
  intro J
  let U := I.points ∪ J.points
  have old : I.points ⊆ U := Finset.subset_union_left
  have new : J.points ⊆ U := Finset.subset_union_right
  filter_upwards [supported U] with t sup
  obtain ⟨hs,C,hc⟩ := sup
  let f := Tie.guards t.1
  have sub := Tie.confined f old
  have next := Tie.confined f new
  have good := hs.legal old rep.legal
  have valid := hs.legal new edit.result
  have guard := Tie.guarded hs old
  have step := hs.edit old new edit
  have eq : (f.pad I).replace side p L = f.pad J := hs.commute old edit.present L
  have bound : ((f.pad I).replace side p L).points ⊆ f.full U := by rw [eq]; exact next
  have patch := C.patch_edit (Tie.Flags.empty _) good guard sub step bound gone
  rw [eq] at patch
  refine ⟨C.encode side L,by simp [Tie.Coding.encode],?_⟩
  rw [paint t I C hc,paint t J C hc,painted_eq I _ hc,painted_eq J _ hc]
  by_cases h : Tie.leader (f.pad I) ∅ p = side
  · have done : Tie.retire (Tie.prepare (f.pad I) ∅ side p) side p = ∅ := by
      simp [Tie.prepare,h,Tie.retire]
    rw [done,show Tie.prepare (f.pad I) ∅ side p = ∅ by simp [Tie.prepare,h]] at patch
    exact .inl ⟨_,C.legal sub good _,patch.1,patch.2,C.gp sub good _,C.gp next valid _,
      C.disjoint sub _,C.disjoint next _⟩
  obtain ⟨right,_,_⟩ := (Tie.Flags.empty _).hidden step.present h
  have lower := C.lower_edit (Tie.Flags.empty _) good guard sub step h
  have flag : Tie.prepare (f.pad I) ∅ side p = {p} := by simp [Tie.prepare,h]
  rw [flag] at lower patch
  rw [show Tie.retire {p} side p = {p} by simp [Tie.retire,right]] at patch
  exact .inr ⟨_,_,_,⟨C.legal sub good _,lower.1,lower.2,C.gp sub good _,C.gp sub good _,
      C.disjoint sub _,C.disjoint sub _⟩,C.legal sub good _,patch.1,patch.2,
    C.gp sub good _,C.gp next valid _,C.disjoint sub _,C.disjoint next _⟩

end DCH.Unified.Merger.PosState
