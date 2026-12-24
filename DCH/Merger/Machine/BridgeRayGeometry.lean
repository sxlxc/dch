module

public import DCH.Merger.Machine.BridgeRayScan

/-! The first open bracket on the opposite source identifies exactly the
vertical side event, including the two directions of a singleton source. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay Set
open scoped Classical

theorem bracket_sound (xs : List Cell) (x : ℝ) {a b : Cell} (hit : bracket x xs=some (a,b)) :
    Sweep.SourceEdge xs a b ∧ x∈Ioo a.point.1 b.point.1 := by
  match xs with
  | [] | [_] => contradiction
  | f::g::gs =>
    rw [bracket] at hit
    split at hit
    next high =>
      split at hit
      next low =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact ⟨⟨[],g::gs,rfl,rfl⟩,low,high⟩
      next => contradiction
    next =>
      obtain ⟨edge,inside⟩ := bracket_sound (g::gs) x hit
      exact ⟨edge.cons f,inside⟩
termination_by xs.length

theorem bracket_exists (xs : List Cell) (x : ℝ) (inc : xs.Pairwise (fun a b => a.point.1<b.point.1))
    (apart : ∀ c∈xs,c.point.1≠x) (small : ∃ c∈xs,c.point.1<x) (large : ∃ c∈xs,x<c.point.1) :
    ∃ a b,bracket x xs=some (a,b) := by
  match xs with
  | [] => simp at small
  | [a] => simp only [List.mem_singleton,exists_eq_left] at small large;exact (small.asymm large).elim
  | f::g::gs =>
    have first := (List.pairwise_cons.mp inc).1
    by_cases early : x<g.point.1
    · have start : f.point.1<x := by
        obtain ⟨c,m,lt⟩ := small
        rcases List.mem_cons.mp m with rfl|m;exact lt;exact (first _ m).trans lt
      exact ⟨f,g,by simp [bracket,early,start]⟩
    · have low : g.point.1<x := lt_of_le_of_ne (le_of_not_gt early) (apart _ (.tail _ List.mem_cons_self))
      obtain ⟨b,mem,gt⟩ := large
      have tail : b∈g::gs := (List.mem_cons.mp mem).resolve_left (fun eq => gt.not_ge (eq ▸ ((first _ List.mem_cons_self).trans low).le))
      obtain ⟨a,b,hit⟩ := bracket_exists (g::gs) x (List.pairwise_cons.mp inc).2 (fun c h => apart _ (.tail _ h))
        ⟨g,List.mem_cons_self,low⟩ ⟨b,tail,gt⟩
      exact ⟨a,b,by simpa only [bracket,early,ite_false] using hit⟩
termination_by xs.length

def above (a b c : Cell) := 0<orient a.point b.point c.point

theorem above_iff {a b c : Cell} (span : c.point.1∈Ioo a.point.1 b.point.1) :
    above a b c ↔ edgeHeight a.point b.point c.point.1<c.point.2 := by
  rw [above,←left_forward (span.1.trans span.2) span.1]
  change (edgeSlope a.point b.point < (c.point.2-a.point.2)/(c.point.1-a.point.1)) ↔ _
  rw [lt_div_iff₀ (sub_pos.mpr span.1),edgeHeight]
  constructor <;> intro h <;> linarith only [h]

def found (xs : List Cell) (tip : Cell) := (bracket tip.point.1 xs).filter fun e => above e.1 e.2 tip

def ordinate (a b tip : Cell) : Point := (tip.point.1,edgeHeight a.point b.point tip.point.1)
def tagged (left : Bool) (a b tip : Cell) : Tagged := ⟨ordinate a b tip,if left then .leftRay else .rightRay⟩

theorem found_iff {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (xs : List Cell) (points : xs.map Cell.point=UpperChain S) (left : Bool) (tip : Cell)
    (ext : endpoint (UpperChain T) left=some tip.point) (z : Tagged) :
    (∃ a b,found xs tip=some (a,b) ∧ tagged left a b tip=z) ↔ sideHit (UpperChain S) (UpperChain T) left=some z := by
  have present := upperVertices_subset _ ((endpoint_spec ..).mp ext).1
  have origin (c : Cell) (mem : c∈xs) : c.point∈UpperChain S := points ▸ List.mem_map_of_mem (f:=Cell.point) mem
  have apart (c : Cell) (mem : c∈xs) : c.point.1≠tip.point.1 := by
    have own := upperVertices_subset _ (mem_upperChain.mp (origin c mem))
    intro eq
    exact Finset.disjoint_left.mp dis own (gp.columns (Finset.mem_union_left T own) (Finset.mem_union_right S present) eq ▸ present)
  constructor
  · rintro ⟨a,b,hit,rfl⟩
    obtain ⟨m,up⟩ := Option.filter_eq_some_iff.mp hit
    obtain ⟨source,span⟩ := bracket_sound _ _ m
    have edge := CrossingRoute.source_adj points source (span.1.trans span.2)
    have roof := edge_roof edge ⟨span.1.le,span.2.le⟩
    have below := (above_iff span).mp (of_decide_eq_true up)
    refine sideHit_spec.mpr ⟨rfl,tip.point,ext,
      ⟨⟨a.point,origin _ source.members.1,span.1⟩,b.point,origin _ source.members.2,span.2⟩,roof ▸ below,?_⟩
    exact Prod.ext rfl roof.symm
  · intro hit
    obtain ⟨tag,c,cend,inner,up,where_⟩ := sideHit_spec.mp hit
    obtain rfl : c=tip.point := Option.some.inj (cend.symm.trans ext)
    obtain ⟨⟨l,lm,lt⟩,r,rm,rt⟩ := inner
    obtain ⟨a,ma,aa⟩ := List.mem_map.mp (points ▸ lm)
    obtain ⟨b,mb,bb⟩ := List.mem_map.mp (points ▸ rm)
    have sorted : xs.Pairwise (fun a b => a.point.1<b.point.1) := (List.pairwise_map (R:=fun a b : Point => a.1<b.1)).mp (points ▸ upperChain_increasing S)
    obtain ⟨a,b,br⟩ := bracket_exists xs tip.point.1 sorted apart ⟨a,ma,aa ▸ lt⟩ ⟨b,mb,bb ▸ rt⟩
    obtain ⟨edge,span⟩ := bracket_sound _ _ br
    have roof := edge_roof (CrossingRoute.source_adj points edge (span.1.trans span.2)) ⟨span.1.le,span.2.le⟩
    have raised := (above_iff span).mpr (roof ▸ up)
    refine ⟨a,b,Option.filter_eq_some_iff.mpr ⟨br,decide_eq_true raised⟩,?_⟩
    have coordinate : ordinate a b tip=(tip.point.1,Overlay.roof (UpperChain S) tip.point.1) := Prod.ext rfl roof.symm
    cases z with
    | mk q kind => exact congrArg₂ Tagged.mk (coordinate.trans where_.symm) tag.symm

end DCH.Merger.Physical.BridgeCode.RayScan
