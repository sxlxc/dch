module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Columns
public import DCH.Unified.Merger.TwoPhaseEngine.CursorMark
import Mathlib.Tactic

/-! Between every consecutive pair of enabled vertices lies a vertex of the clipped chain. Pairing disjointly avoids charging shared endpoints twice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open Set Overlay
variable {u : Loc} {L R : ℝ} {T : Finset Point} {H : Finset Shortcut}

def Increasing (τ : Params) (vs : List Loc) :=
  vs.Pairwise (fun a b => (a.eval τ).1 < (b.eval τ).1)

theorem increasing (m : Cross.Model τ A I x c) (d : Bool) : Increasing τ (x.lane d) := by
  have ord := upperChain_increasing (A.side d).toFinset
  rw [←m.pad.legal.side_canonical,←(m.cert.directions d).source,List.pairwise_map] at ord
  exact ord

theorem landmark (graph : Graph x r base) (m : Cross.Model τ A I x c)
    (mu : u ∈ x.lane d) (mv : v ∈ x.lane d)
    (low : (u.eval τ).1 < (v.eval τ).1) (en : Enabled x v) :
    ∃ z ∈ ClippedChain (A.side d).toFinset (x.family τ d),
      (u.eval τ).1 ≤ z.1 ∧ z.1 ≤ (v.eval τ).1 := by
  have dir := m.cert.directions d
  have vert := vertex m mv
  cases tag : v.shortcut with
  | none =>
    have clip : v.eval τ ∈ clippedRegion (upperClosure (A.side d).toFinset) (x.family τ d) := by
      refine mem_clippedRegion.mpr ⟨vert.1,fun k mk => le_of_not_gt fun lt => ?_⟩
      obtain ⟨z,mz,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
      have hit := (dir.owners v mv z mz).mpr ⟨k,ev,lt⟩
      rw [tag] at hit
      contradiction
    exact ⟨v.eval τ,⟨clip,fun _ ha _ hb seg =>
      vert.2 (mem_clippedRegion.mp ha).1 (mem_clippedRegion.mp hb).1 seg⟩,low.le,le_rfl⟩
  | some i =>
    have side := DisjointCoreFront.lane_side graph mv
    obtain ⟨a,pair,ne⟩ := en.resolve_left (by simp [tag])
    rw [side] at pair
    have ma := pair.mem.1
    have mem := graph.shortcut _ (inAll mv) i tag
    rw [side] at mem
    obtain ⟨cut,mc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,ev,lt⟩ := (dir.owners v mv cut mc).mp tag
    have hit : k ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩)
    have free : (a.eval τ).2 ≤ k.height (a.eval τ).1 :=
      le_of_not_gt fun bad => ne (((dir.owners a ma cut mc).mpr ⟨_,ev,bad⟩).trans tag.symm)
    obtain ⟨pre,tail,eq⟩ := pair
    have ord := increasing m d
    unfold Increasing at ord
    rw [eq] at ord mu
    obtain ⟨_,main,before⟩ := List.pairwise_append.mp ord
    have av := (List.pairwise_cons.mp main).1 v List.mem_cons_self
    have ua : (u.eval τ).1 ≤ (a.eval τ).1 := by
      rcases List.mem_append.mp mu with pre|rest
      · exact (before _ pre _ List.mem_cons_self).le
      rcases List.mem_cons.mp rest with rfl|rest
      · rfl
      rcases List.mem_cons.mp rest with rfl|after_
      · exact (lt_irrefl _ low).elim
      exact (low.not_ge (((List.pairwise_cons.mp main.tail).1 _ after_).le)).elim
    obtain ⟨z,mz,vu,zv⟩ := TwoPhaseEngine.Cursor.landmark hit dir.apart vert lt
      (vertex m ma) free (east:=false) (neg_lt_neg av)
    exact ⟨z,mz,ua.trans (neg_le_neg_iff.mp zv),neg_le_neg_iff.mp vu⟩

def Marks (τ : Params) (T : Finset Point) (H : Finset Shortcut) (vs : List Loc) :=
  ∀ u ∈ vs, ∀ v ∈ vs, (u.eval τ).1 < (v.eval τ).1 →
  ∃ z ∈ ClippedChain T H, (u.eval τ).1 ≤ z.1 ∧ z.1 ≤ (v.eval τ).1

theorem gather {L : ℝ} (vs : List Loc) (ord : Increasing τ vs) (hit : Marks τ T H vs)
    (range : ∀ v ∈ vs, (v.eval τ).1 ∈ Icc L R) :
    ∃ xs : List Point, xs.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ z ∈ xs, z ∈ ClippedChain T H ∧ z.1 ∈ Icc L R) ∧ vs.length ≤ 2*xs.length+1 := by
  match vs with
  | [] | [_] => exact ⟨[],by simp⟩
  | a::b::tail =>
    obtain ⟨z,mz,l,r⟩ := hit a List.mem_cons_self b (by simp)
      ((List.pairwise_cons.mp ord).1 b List.mem_cons_self)
    have lower := (range a List.mem_cons_self).1.trans l
    have upper_ := r.trans (range b (by simp)).2
    cases tail with
    | nil => exact ⟨[z],by simp [mz,lower,upper_]⟩
    | cons y rest =>
      have sub : y::rest ⊆ a::b::y::rest := fun _ n =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ n)
      have ord' := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2
      have fromY : ∀ v ∈ y::rest, (v.eval τ).1 ∈ Icc (y.eval τ).1 R := by
        intro v mv
        refine ⟨?_,(range _ (sub mv)).2⟩
        rcases List.mem_cons.mp mv with rfl|mv
        · exact le_rfl
        exact ((List.pairwise_cons.mp ord').1 _ mv).le
      obtain ⟨xs,sort,points,le⟩ := gather (L:=(y.eval τ).1) (y::rest) ord'
        (fun _ mu _ mv => hit _ (sub mu) _ (sub mv)) fromY
      have zy := r.trans_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1
        y List.mem_cons_self)
      refine ⟨z::xs,List.pairwise_cons.mpr ⟨fun _ n => zy.trans_le (points _ n).2.1,sort⟩,?_,?_⟩
      · intro w mw
        rcases List.mem_cons.mp mw with rfl|mw
        · exact ⟨mz,lower,upper_⟩
        obtain ⟨hit,lo,hi⟩ := points _ mw
        exact ⟨hit,(lower.trans zy.le).trans lo,hi⟩
      simp only [List.length_cons] at *
      omega
termination_by vs.length

end DCH.Unified.Merger.PhysMergerFinal.Selective
