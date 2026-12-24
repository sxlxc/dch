module

public import DCH.Merger.ExchangeAnchors
public import DCH.Merger.Machine.ReplaceReleaseDispatch

/-! The same paid execution preserves both ends of a doubly bracketed
strip. The proof uses station-key equality on contact and the blank
certificate on a completely clipped edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}


open Exchange (Braced)
namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

variable {w : Depot I d X} {Y : Inputs} {out : CallResult (Cabinet Y d X)}

def reversible (f : Cabinet I d X) := Braced f.arc.low f.arc.high f.K

theorem geometry (valid : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    Exchange.Geometry X V f.arc.G f.K := by
  have base := valid.shelled.stationed.ported.tapes.base
  obtain ⟨gen,apart⟩ := input_geometry I d gp ex
  rw [←valid.source] at gen apart
  exact ⟨gen,apart,base.main.housed.cuts,base.localCut⟩

theorem exchange_ready (valid : f.Valid) (ok : reversible f) :
    Exchange.Ready f.arc.forward f.arc.reverse :=
  ⟨ok,valid.shelled.stationed.ported.tapes.base.main.spaced,
    valid.shelled.stationed.ported.tapes.base.reverse⟩

theorem Schedule.preserve {result : CallResult (Cabinet (I.replace d p L) d X)}
    (exec : Schedule I d p L handle reuse csp f result lost issued)
    (ok : reversible f) (legal : I.Legal) (inside : f.Interior p lo hi)
    (now : Exchange.Geometry X T result.state.arc.G result.state.K) :
    reversible result.state := by
  cases exec with
  | @contact f _ _ _ _ t done_ _ =>
    let bracket : InteriorEdit I d p lo hi f.arc.G f.arc.low f.arc.high := ⟨inside.1,inside.2⟩
    obtain ⟨l,r⟩ := bracket.anchors legal t.opened.post
    have edge := done_.joined.same_marks.bounds
    have low : t.arc.low.point=f.arc.low.point := edge.1.trans done_.forward.checked.bill.low
    have high : t.arc.high.point=f.arc.high.point := edge.2.trans done_.forward.checked.bill.high
    exact Exchange.Braced.anchored ok now t.opened.post.valid l r low high inside.2.1 inside.2.2
  | @blank f _ _ t _ =>
    let bracket : InteriorEdit I d p lo hi f.arc.G f.arc.low f.arc.high := ⟨inside.1,inside.2⟩
    obtain ⟨l,r⟩ := bracket.anchors legal t.opened.post
    exact Exchange.Braced.anchored ok now t.opened.post.valid l r
      (t.edit.point f.arc.low) (t.edit.point f.arc.high) inside.2.1 inside.2.2

theorem Run.preserve {ret : CallResult (Depot Y d X)}
    (exec : Run w (w.loc.locate p) L reuse csp ret)
    (valid : w.Valid) (ok : reversible w.cabinet) (legal : LegalReplace I d p L)
    (range : w.cabinet.InRange p L) (after : ret.state.Valid)
    (gp : GeneralPosition Y.points) (ex : exclusive Y) : reversible ret.state.cabinet := by
  cases exec with
  | keep => exact ok
  | @replace q out lost issued read diff _ pass =>
    have pivot := valid.valid.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
    have same : p=q := Option.some.inj (pivot.symm.trans read)
    subst q
    have gone : p∉L := by
      intro kept
      have yes : (w.cabinet.test (w.loc.locate p) L).ret=decide (p∈L) := valid.valid.test legal
      simp only [kept,decide_true] at yes
      exact Bool.noConfusion (diff.symm.trans yes)
    obtain ⟨l,h,inside⟩ := range gone
    have cur := geometry after.valid gp ex
    exact pass.preserve ok valid.valid.legal inside cur

end Reclaim

end DCH.Merger.Physical.PaperReplace
