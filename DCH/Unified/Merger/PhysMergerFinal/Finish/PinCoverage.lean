module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Landing
import Mathlib.Tactic

/-! A cache carrying an assigned pin must name the unique spine interval over its column. It suffices to show the required cache entries are occupied. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Overlay Set
variable {C : Columns} {A : Inputs} {τ : Params}
  {z z' : SiteData} {xs : List SiteData} {a : ℝ}

theorem interval_unique (ord : xs.Pairwise (fun z y => C.hi z ≤ C.lo y))
    (m : z ∈ xs) (n : z' ∈ xs) (one : a ∈ Ico (C.lo z) (C.hi z))
    (two : a ∈ Ico (C.lo z') (C.hi z')) : z = z' := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp m with rfl|ms
    · rcases List.mem_cons.mp n with rfl|ns
      · rfl
      exact (one.2.not_ge ((first _ ns).trans two.1)).elim
    rcases List.mem_cons.mp n with rfl|ns
    · exact (two.2.not_ge ((first _ ms).trans one.1)).elim
    exact ih tail ms ns

def PinCoverage (τ : Params) (A : Inputs) (x : Data) (h : Heap) (d : Bool) :=
  ∀ P : History.Pair τ (A.side (!d)).toFinset (A.side d).toFinset
      (x.family τ d) (x.family τ (!d)) (History.plain x (!d)) (History.plain x d),
    ∀ v ∈ x.lane d, PinnedVertex τ A x d v →
      (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 →
      (v.eval τ).1 ∈ Historical.forwardZone (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d) →
      ∃ row, h.lookup v.cache = some row ∧ row 8 ≠ .nil

theorem coverage_of_pinned (ok : Pinned τ A x h C d) : PinCoverage τ A x h d := by
  intro P v mv active pos zone
  obtain ⟨_,_,_,_,_,_,r,lk,h⟩ := ok P v mv active pos zone
  exact ⟨_,lk,by rw [h];simp⟩

theorem pinned_of_assigned (cert : BareCertificate τ A x) (pad : TieBookWrapper.Padded I A)
    (shape : SpineCore.Init.Axis.Shape τ A x C)
    (pins : Assigned x τ C h) (covered : PinCoverage τ A x h d) :
    Pinned τ A x h C d := by
  intro P v mv active pos zone
  obtain ⟨row,lk,occupied⟩ := covered P v mv active pos zone
  obtain ⟨_,w,m,ptr,inside,_⟩ := (pins _ (inAll mv) row lk).resolve_left occupied
  have vert : v.eval τ ∈ upperVertices (A.side d).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←(cert.directions d).source]
    exact List.mem_map_of_mem mv
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) :
      (v.eval τ).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex vert
  obtain ⟨a,ld,z,mz,eq,lt⟩ := SpineCore.Init.Axis.landing P.archive P.ordinary (shape.bounds d)
    ⟨pos.1,pos.2.lt_of_ne (ne P.f)⟩ zone ne
  rw [←shape.streams] at mz
  have hit := (List.mem_filter.mp mz).1
  obtain rfl := interval_unique shape.order.sorted m hit inside ⟨eq.le.trans ld.le,lt⟩
  exact ⟨_,ld,_,hit,eq,lt,row,lk,ptr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
