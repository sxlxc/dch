module

public import DCH.Merger.SearchSpineCrossFields
public import DCH.Merger.Machine.LostEqualityStableEdge
import Mathlib.Tactic

/-! Install the four source pointers on each emitted crossing.
The stationary edge is preserved elsewhere. The edited edge stays
adjacent because those crossings lie strictly beyond the anchors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing Links
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}
variable {bits : SideBits} {d left right : Bool}

variable {lo hi : Point}
open ReverseJobs

open PointerMachine Physical.BridgeCode.CertificateDifference FingerTree.Code
variable {heap : Storage} {faces updated : EdgeFields}
  {indices : Point → ℕ}
local notation "inside_" => interior patch.window.live

abbrev FaceData := EndRow × EndRow

def EdgeFields.get (faces : EdgeFields) (i : Ref) : FaceData := (faces.moving i,faces.fixed i)

def attachEdges (g : Store) (heap : Storage) (faces : EdgeFields) (xs : Tape)
    (entries : List (ℕ × FaceData)) : TimeM ℕ EdgeFields := do
  TimeM.tick 4
  let out ← distribute g heap faces.get xs entries
  return ⟨fun i => (out i).1,fun i => (out i).2⟩

variable {items : Point → FaceData}

def ContainsEdges (S T : Finset Point) (qs : List Point) (items : Point → FaceData) :=
  ∀q∈qs,OnEdge T q (items q).1 ∧ OnEdge S q (items q).2

theorem attach_initial (cv : Cover ss rev xs) (valid : Valid g xs) (wide : u.point.1<w.point.1)
    (jobs : ContainsEdges S T (crossingPoints ss) items)
    (rows : ∀q∈crossingPoints ss,Column heap (indices q,q.1)) :
    let out := attachEdges g heap faces xs (dataRows indices items (crossingPoints ss))
    BothEdges S T w.point (crossingPoints ss) out.ret ∧ out.time≤32*xs.length+37 := by
  obtain ⟨yes,time⟩ := distribute_exact (old:=faces.get) (items:=items) cv.1 valid (List.Subset.refl _)
    cv.1 wide ss.crossing_order (fun _ m => cv.stops m) rows
  simp only [attachEdges,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  refine ⟨?_,by omega⟩
  intro q m
  simp only [yes q,ite_eq_left m]
  exact jobs q m

theorem OnEdge.carry {f : EndRow} (ok : OnEdge V c f)
    (edit : v.Valid V T) (l : v.leftEnd=some lo) (r : v.rightEnd=some hi)
    (out : c.1<lo.1 ∨ hi.1<c.1) : OnEdge T c f := by
  obtain ⟨a,b,h,edge,span⟩ := ok
  exact ⟨a,b,h,outside_edge edit l r edge span out,span⟩

theorem attach_edited (win : Window a₀.point b₀.point i₀.point j₀.point left right k)
    (phase : PhaseStream patch arr phaseWork)
    (fr : FringeInput part prior v lo hi T)
    (bracket : patch.low.point.1<lo.1 ∧ hi.1<patch.high.point.1)
    (full : ∀e : EdgeEquality S T H,patch.low.point.1<e.point.1 ∧ e.point.1<patch.high.point.1 →
      e.point∈inside_)
    (after : Cover ss rev k.after) (valid : Valid h k.after)
    (initial : BothEdges S V b₀.point (crossingPoints hist) faces)
    (jobs : ContainsEdges S T inside_ items)
    (rows : ∀q∈inside_,Column heap (indices q,q.1)) :
    let out := attachEdges h heap faces k.fresh (dataRows indices items inside_)
    BothEdges S T w.point (crossingPoints ss) out.ret ∧
    OffWindow b₀.point inside_ faces.moving out.ret.moving ∧
    OffWindow b₀.point inside_ faces.fixed out.ret.fixed ∧ out.time≤32*k.fresh.length+37 := by
  obtain ⟨l,r,line,wide,inside⟩ := win.tickets phase fr.width after
  have order := right_order patch.window.live
  rw [interior_append _ phase.span] at order
  obtain ⟨yes,time⟩ := distribute_exact (old:=faces.get) (items:=items) after.1 valid (fresh_sub k)
    line wide (List.pairwise_append.mp order).1 inside rows
  simp only [attachEdges,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  refine ⟨?_,?_,?_,by omega⟩
  · intro q m
    simp only [yes q]
    by_cases current : q∈inside_
    · rw [ite_eq_left current]
      exact jobs q current
    rw [ite_eq_right current,(frame patch).2.1]
    obtain ⟨moving,fixed⟩ := initial q (survived_elsewhere phase m current)
    refine ⟨moving.carry fr.edit fr.left fr.right ?_,fixed⟩
    obtain ⟨e,rfl⟩ := crossing_point m
    rcases lt_or_ge patch.low.point.1 e.point.1 with lt|le
    · exact .inr (bracket.2.trans_le (le_of_not_gt (fun gt => current (full e ⟨lt,gt⟩))))
    · exact .inl (le.trans_lt bracket.1)
  · intro p no
    rw [(frame patch).2.1] at yes
    exact congrArg Prod.fst ((yes p).trans (ite_eq_right no))
  · intro p no
    rw [(frame patch).2.1] at yes
    exact congrArg Prod.snd ((yes p).trans (ite_eq_right no))

end Spine
end DCH.Merger.ReversePatch
