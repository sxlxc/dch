module
public import DCH.Unified.Merger.PhysMergerStep.Patch
public import DCH.Unified.Merger.PhysMergerStep.Exterior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

open Set Exchange

private theorem slab {lane : List Loc} {τ : Params} {S : Finset Point}
    (chain : ChainAt lane τ S) (l r : ℝ) :
    ∃ pre mid post, lane = pre ++ mid ++ post ∧
      mid.map (Loc.eval τ) = closedPart (UpperChain S) l r := by
  suffices ∀ ps : List Point, ps.Pairwise (fun a b => a.1 < b.1) →
      ∃ a b, ps = a ++ closedPart ps l r ++ b by
    obtain ⟨a,b,eq⟩ := this _ (upperChain_increasing S)
    obtain ⟨xs,post,cut,rest,_⟩ := List.map_eq_append_iff.mp (chain.order.trans eq)
    obtain ⟨pre,mid,rfl,_,points⟩ := List.map_eq_append_iff.mp rest
    exact ⟨pre,mid,post,cut,points⟩
  intro ps inc
  induction ps with
  | nil => exact ⟨[],[],rfl⟩
  | cons q ps ih =>
    obtain ⟨lt,more⟩ := List.pairwise_cons.mp inc
    by_cases h : q.1 ∈ Icc l r
    · have frontPart (zs : List Point) (ord : zs.Pairwise (fun a b => a.1 < b.1))
          (bound : ∀ z ∈ zs, l ≤ z.1) : ∃ b, zs = closedPart zs l r ++ b := by
        induction zs with
        | nil => exact ⟨[],rfl⟩
        | cons u us step =>
          obtain ⟨gt,tail⟩ := List.pairwise_cons.mp ord
          by_cases low : u.1 ≤ r
          · obtain ⟨b,eq⟩ := step tail (fun _ m => bound _ (.tail _ m))
            exact ⟨b,by simpa [closedPart,bound u List.mem_cons_self,low] using eq⟩
          have nil : closedPart us l r = [] := List.filter_eq_nil_iff.mpr fun z m test =>
            low ((gt _ m).le.trans (of_decide_eq_true test).2)
          exact ⟨u::us,by
            have off : u.1 ∉ Icc l r := fun m => low m.2
            simp only [closedPart] at nil ⊢
            simp only [List.filter_cons,decide_eq_true_eq,off,ite_false,nil,List.nil_append]⟩
      obtain ⟨b,eq⟩ := frontPart (q::ps) inc (by
        intro z mz
        rcases List.mem_cons.mp mz with rfl|m
        · exact h.1
        exact h.1.trans (lt _ m).le)
      exact ⟨[],b,eq⟩
    obtain ⟨a,b,eq⟩ := ih more
    exact ⟨q::a,b,by simpa only [closedPart,List.filter_cons,decide_eq_true_eq,h,ite_false,
      List.cons_append] using congrArg (q :: ·) eq⟩

def BandSources (τ : Params) (x data : Data) (b : Bool) (J : Inputs) (G : Finset Point)
    {V : Finset Point} (view : SpliceView) (bands : List
      (SiteBand ((painted τ J G).side (!b)).toFinset V (x.family τ b))) :=
  ∃ rows, List.Forall₂ (HistoricalRow τ view (x.family τ (!b))) bands rows ∧
    1 ≤ rows.length ∧ rows.length ≤ 24 ∧
    (∃ pre post, History.plain x (!b) = pre ++ (stream false rows ++ post)) ∧
    (∃ pre post, History.plain x b = pre ++ (stream true rows ++ post)) ∧
    (stream true rows).length = History.reverseCount bands ∧
    (∀ z ∈ stream true rows, z ∈ data.archive b) ∧
    ∀ band ∈ bands, ∃ pre mid post, data.lane (!b) = pre ++ mid ++ post ∧
      mid.map (Loc.eval τ) = closedPart (UpperChain ((painted τ J G).side (!b)).toFinset)
        band.lo band.hi ∧
      let e := Cursor.bandEnds (data.lane b) ((painted τ J G).side b).toFinset band
      Cursor.Slice (data.lane b) e.head e.tail e.west e.east

theorem band_sources (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    {τ : Params} {view : SpliceView} (w : History.GuardAt τ I J K G b x a lo hi view)
    (visible : view.old ∈ upperVertices (((painted τ J G).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point))
    (chain : ChainAt (data.lane (!b)) τ ((painted τ J G).side (!b)).toFinset) :
    BandSources τ x data b J G view w.faces.part.live.bands := by
  obtain ⟨rows,al,l,h,fw,bw,n⟩ := historical_rows w visible
  refine ⟨rows,al,l,h,fw,bw,n,?_,?_⟩
  · intro z mz
    obtain ⟨left,right,_⟩ := reverse_descriptor al z mz
    obtain ⟨_,_,eq⟩ := bw
    exact equality_exterior out.edit.edit (by rw [eq];simp [mz]) left right
  intro band _
  obtain ⟨pre,mid,post,cut,pts⟩ := slab chain band.lo band.hi
  exact ⟨pre,mid,post,cut,pts,Cursor.band_slice _ _ _⟩

end DCH.Unified.Merger.PhysMergerStep
