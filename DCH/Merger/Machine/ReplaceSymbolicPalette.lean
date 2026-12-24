module

public import DCH.Merger.Machine.ReplaceSymbolicClassifier

import Mathlib.Tactic

/-! The finite pool needed to interpret a history. It contains every possible input priority and both sets of guard points. It is used to prove uniformity and is never traversed by an operation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

namespace Search
open BridgeCode (Rules classifier)
variable {D E : Finset Payload} {a b : Payload}

def palette (A : Finset Point) :=
  ((Tie.pool A).image Payload.source ∪
    Finset.univ.image (fun p : Boundary × Level => Payload.border p.1 p.2)) ∪
      Finset.univ.image Payload.guard

theorem split {q : Point} {f : Rim.Frame} (m : q∈f.full A) :
    q∈A ∨ ∃b : Boundary,q=b.pick f := by
  simp only [Rim.Frame.full,Rim.Frame.outside,Rim.Frame.middle,Rim.Frame.first,Rim.Ends.mem] at m
  rcases m with h|h|h|h|h|h|h|h|h
  · exact .inr ⟨⟨.hidden,true⟩,h⟩
  · exact .inr ⟨⟨.hidden,false⟩,h⟩
  · exact .inr ⟨⟨.outer,true⟩,h⟩
  · exact .inr ⟨⟨.outer,false⟩,h⟩
  · exact .inr ⟨⟨.gate,true⟩,h⟩
  · exact .inr ⟨⟨.gate,false⟩,h⟩
  · exact .inr ⟨⟨.inner,true⟩,h⟩
  · exact .inr ⟨⟨.inner,false⟩,h⟩
  · exact .inl h

theorem covered {q : Point} {H : Finset Point} (sub : I.points⊆A)
    (m : q∈(s.inner.pad (s.code.paint H (s.outer.pad I))).points) :
    q∈(palette A).image (point s) := by
  rw [Rim.Frame.points] at m
  rcases split m with old|⟨c,eq⟩
  · rw [Tie.Coding.all] at old
    obtain ⟨r,mr,rfl⟩ := Finset.mem_image.mp old
    have h := Tie.within H (Tie.confined s.outer sub) mr
    rcases split (Tie.mem_pool.mp h) with real|⟨c,hc⟩
    · exact Finset.mem_image.mpr ⟨Payload.source r,Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Tie.mem_pool.mpr real))),rfl⟩
    · refine Finset.mem_image.mpr ⟨Payload.border c r.level,Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,r.level),Finset.mem_univ _,rfl⟩)),?_⟩
      change s.code.send ⟨c.pick s.outer,r.level⟩=s.code.send r
      rw [←hc]
  · exact Finset.mem_image.mpr ⟨Payload.guard c,Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c)),eq.symm⟩

def xTest : MvPolynomial (Fin 2 × Bool) ℝ :=
  MvPolynomial.X (1,false)-MvPolynomial.X (0,false)

def before (a b : Payload) := Board.positive xTest ![a,b]

theorem before_spec (a b : Payload) : ∀ᶠ s in (scale.filter : Filter Setting),
    before a b=decide ((point s a).1<(point s b).1) := by
  filter_upwards [Board.positive_correct xTest ![a,b]] with s ok
  simpa [xTest,evalAt,coordinate,before,sub_pos] using ok

structure Good (s : Setting) (D : Finset Payload) : Prop where
  classifier : ∀r : Rows,(∀i,r i∈D) → Correct s r (probe.answer r)
  order : ∀a∈D,∀b∈D,before a b=decide ((point s a).1<(point s b).1)

theorem good (D : Finset Payload) : ∀ᶠ s in (scale.filter : Filter Setting),Good s D := by
  have all : ∀ᶠ s in (scale.filter : Filter Setting),∀a∈D,∀b∈D,
      before a b=decide ((point s a).1<(point s b).1) :=
    (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => before_spec a b
  filter_upwards [uniform D,all] with s h k
  exact ⟨h,k⟩

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
