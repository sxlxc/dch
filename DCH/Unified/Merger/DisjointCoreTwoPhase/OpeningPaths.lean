module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TicketWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

open PerturbCmp Filter Direct
variable {s : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {xs : List SiteData} {side flip : Bool} {pivot : Point}
    {L : List Point} {S V T : Finset Point} {H : Finset Shortcut}

theorem openingSlice_partition (T : Finset Point) (lane : List Loc) (lo hi : ℝ) :
    let (pre,vs,post) := openingSlice T lane lo hi
    lane = pre ++ vs ++ post := by
  simp only [openingSlice,List.append_assoc,List.take_append_drop]

def OpeningPath (x : Data) (s : State) (b : Bool) (T : Finset Point)
    (band : SiteBand S V H) (z : SiteData) : Prop :=
  let (_,vs,_) := openingSlice T (x.lane b) band.lo band.hi
  ∀ back : Bool, (boundary z back).kind ≠ .inverted →
    Path s.heap back (field s.heap (boundary z back).addr 3) (field s.heap z.addr (outer back))
      (if back then (points x b true vs).reverse else points x b false vs) ∧
    sliceLen s.heap (back,z) = vs.length

theorem OpeningStops.path {x : Data} {b : Bool} {z : SiteData} {band : SiteBand S V H}
    (stops : OpeningStops s.heap (x.lane b) T band z) (live : Live x s.heap b) :
    OpeningPath x s b T band z := by
  have part := openingSlice_partition T (x.lane b) band.lo band.hi
  unfold OpeningStops at stops
  unfold OpeningPath
  generalize openingSlice T (x.lane b) band.lo band.hi = triple at *
  obtain ⟨pre,vs,post⟩ := triple
  intro back noninv
  obtain ⟨hd,bd⟩ := stops back noninv
  simp only [sliceLen,hd,bd]
  cases back
  · have p := live.forward part
    exact ⟨p,by simpa [points] using p.measure⟩
  have p := (live.backward part).1
  exact ⟨p,by simpa [points] using p.measure⟩

theorem TwoPhaseInput.opening_paths
    (input : TwoPhaseInput s d J G old xs I K side pivot L flip extra) :
    ∃ x : Data, x.lane = d.lane ∧ ∀ᶠ τ in levels,
      ∃ w : GeometricWindow τ I J K G side pivot L flip x xs, w.opening = s.heap ∧
      w.model.part.live.bands.Forall₂ (fun band z =>
        OpenBand τ ((painted τ J G).side (!side)).toFinset band z ∧
        OpeningPath x s (!side) ((painted τ J G).side (!side)).toFinset band z) xs := by
  obtain ⟨x,_,_,lane,layout,geo⟩ := input.geometry
  obtain ⟨_,_,core,aux,_,_,live,_⟩ := layout.layout
  have rows := (live (!side)).mono (g:=s.heap) (fun _ _ lk => core.read ((swapSplit aux).read lk))
  refine ⟨x,lane,?_⟩
  filter_upwards [geo] with τ win
  obtain ⟨w,eq⟩ := win
  refine ⟨w,eq,w.aligned.imp ?_⟩
  intro band z pair
  exact ⟨pair.1,OpeningStops.path (by rw [← eq];exact pair.2) rows⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
