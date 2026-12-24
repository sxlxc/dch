module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Landing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}

def edge (high : Bool) (z : SiteData) := if high then z.hi else z.lo
def column (c : Columns) (high : Bool) (z : SiteData) := if high then c.hi z else c.lo z
def check (high : Bool) := Compare.routine high false true
def cost (high : Bool) := (Compare.probe high false true).cost

structure Survey (x : Data) (r : ℕ) (g : Heap) (τ : Params) (c : Columns) : Prop where
  order : Ordered x c
  sorted : ∀ d, (x.lane d).Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1)
  origin : ∀ z ∈ spine x, z.lo.vertex ∈ x.all → z.lo.vertex.side = z.polarity
  test : ∀ v ∈ x.all, ∀ z ∈ spine x, ∀ high (s : Mem) h f, Mask g h (schedule x) →
    Split s.heap h f → s.reg 13 = .ptr (edge high z).addr → s.reg 0 = .ptr v.cache →
    ∃ u, (check high).Runs s u (cost high) s.size ∧ u.heap = s.heap ∧
      u.reg 14 = Shadow.bit (decide (column c high z ≤ (v.eval τ).1))

theorem matches_of_mem (cert : BareCertificate τ A x) (ok : A.Legal) (mz : z ∈ History.plain x d) :
    ∃ a b : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset (x.family τ (!d)),
      z.lo.matches τ false a ∧ z.hi.matches τ true b := by
  obtain ⟨_,_,rows⟩ := History.realize (cert.directions d).archive (ok.side_canonical (!d))
  have get {α β : Type} {R : α → β → Prop} {as bs} {b : β}
      (a : List.Forall₂ R as bs) (m : b ∈ bs) : ∃ u, R u b := by
    induction a with
    | nil => contradiction
    | cons h _ ih =>
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,h⟩
      exact ih m
  obtain ⟨u,p⟩ := get rows mz
  exact ⟨u.lo,u.hi,p.low,p.high⟩

theorem survey (live : LiveGraph x r base g tab) (cert : BareCertificate τ A x)
    (pad : TieBookWrapper.Padded I A) (ok : Compare.Uniform x τ) (sh : Shape τ A x c) :
    Survey x r g τ c := by
  refine ⟨sh.order,?_,?_,?_⟩
  · intro d
    have ord := upperChain_increasing (A.side d).toFinset
    rw [←pad.legal.side_canonical,←(cert.directions d).source,List.pairwise_map] at ord
    exact ord
  · intro z mz ma
    have mem : z ∈ History.plain x z.polarity := by rw [←sh.streams]; simp [mz]
    obtain ⟨a,b,match_,_⟩ := matches_of_mem cert pad.legal mem
    have vert : z.lo.vertex.eval τ ∈ upperVertices (A.side z.polarity).toFinset := by
      cases a with
      | selected k => rw [match_.2.1]; exact k.rays.vertex
      | equality i => rw [match_.2.1]; exact i.edge.2.1
    obtain ⟨j,mj⟩ : ∃ j, z.lo.vertex ∈ x.lane j :=
      (List.mem_append.mp ma).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have other : z.lo.vertex.eval τ ∈ upperVertices (A.side j).toFinset := by
      rw [←mem_upperChain,←pad.legal.side_canonical,←(cert.directions j).source]
      exact List.mem_map_of_mem mj
    rw [DisjointCoreFront.lane_side live.graph mj]
    have u := upperVertices_subset _ vert
    have l := upperVertices_subset _ other
    cases e : z.polarity <;> rw [e] at u <;> cases j
    · rfl
    · exact (Finset.disjoint_left.mp pad.apart u l).elim
    · exact (Finset.disjoint_left.mp pad.apart l u).elim
    rfl
  intro v mv z mz high s h f mask sp cur query
  have mem : z ∈ History.plain x z.polarity := by rw [←sh.streams];simp [mz]
  obtain ⟨a,b,l,u⟩ := matches_of_mem cert pad.legal mem
  have ref := sh.bounds (!z.polarity)
  rw [Bool.not_not] at ref
  obtain ⟨lo,hi⟩ := ref z mem a b l u
  have hit := (spine_scan x).sub mz
  cases high
  · rw [column,ite_eq_right (by decide),lo]
    exact Compare.runs live mask sp cert pad ok hit (by simp) mv false true l cur query
  rw [column,ite_eq_left rfl,hi]
  exact Compare.runs live mask sp cert pad ok hit (by simp) mv false true u cur query

theorem siteView (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (mz : z ∈ spine x) : ∃ row, h.lookup z.addr = some row ∧
      row 2 = .ptr z.lo.addr ∧ row 3 = .ptr z.hi.addr := by
  have m := (spine_scan x).sub mz
  obtain ⟨d,mem⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  have lk := ((live.graph.resident d).rows i hi).1
  rw [e] at lk
  obtain ⟨_,rd,eq⟩ := mask.read (ViewPlacement.internal live.graph live.placed
    (.inr (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩)) lk)
  exact ⟨_,rd,eq 2 (by decide),eq 3 (by decide)⟩
theorem site (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (mz : z ∈ spine x) : ∃ row, h.lookup z.addr = some row ∧
      row 2 = .ptr z.lo.addr ∧ row 3 = .ptr z.hi.addr :=
  siteView live.view mask mz

end Pin

end DCH.Unified.Merger.SpineCore.Init
