module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Cell
import Mathlib.Tactic

/-! The last descriptor of a skipped lower cell is within one lane vertex of the next column. -/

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

open Set

def Local (x : Data) (w : SpineBack.Window) (I : Inputs) (G : Finset Point) :=
  ∀ᶠ τ in levels, ∀ d, ∀ v ∈ w.clipped d, ∃ z ∈ w.sites.mid,
    Located τ (Axis.columns τ (painted τ I G) x) v z

theorem vertex (m : Cross.Model τ A I x c) (mv : v ∈ x.lane d) :
    v.eval τ ∈ upperVertices (A.side d).toFinset := by
  rw [←mem_upperChain,←m.pad.legal.side_canonical,←(m.cert.directions d).source]
  exact List.mem_map_of_mem mv

theorem high (m : Cross.Model τ A I x c) (mz : z ∈ spine x)
    (ma : z.hi.vertex ∈ x.all) :
    z.hi.vertex ∈ x.lane z.polarity ∧ (z.hi.vertex.eval τ).1 ≤ c.hi z ∧
      ∀ w ∈ x.lane z.polarity, (z.hi.vertex.eval τ).1 < (w.eval τ).1 → c.hi z ≤ (w.eval τ).1 := by
  have mem : z ∈ History.plain x z.polarity := by rw [←m.shape.streams]; simp [mz]
  obtain ⟨a,b,p,h⟩ := matches_of_mem m.cert m.pad.legal mem
  have ref := m.shape.bounds (!z.polarity)
  rw [Bool.not_not] at ref
  obtain ⟨_,e⟩ := ref z mem a b p h
  have vert : z.hi.vertex.eval τ ∈ upperVertices (A.side z.polarity).toFinset := by
    cases b with
    | selected k => rw [h.2.1]; exact k.rays.vertex
    | equality i => rw [h.2.1]; exact i.edge.1
  constructor
  · obtain ⟨j,mj⟩ : ∃ j, z.hi.vertex ∈ x.lane j :=
      (List.mem_append.mp ma).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have u := upperVertices_subset _ vert
    have l := upperVertices_subset _ (vertex m mj)
    cases q : z.polarity <;> rw [q] at u <;> cases j
    · exact mj
    · exact (Finset.disjoint_left.mp m.pad.apart u l).elim
    · exact (Finset.disjoint_left.mp m.pad.apart l u).elim
    exact mj
  rw [e]
  cases b with
  | selected k =>
    rw [h.2.1]
    exact ⟨le_rfl,fun _ _ lt => lt.le⟩
  | equality i =>
    rw [h.2.1]
    exact ⟨i.column.1.le,fun w mw lt => i.column.2.le.trans (i.edge.2.2.2 _ (vertex m mw) lt)⟩

theorem lower_start (m : Cross.Model τ A I x c) (sv : Survey x r g τ c)
    (chain : spine x = l ++ (z::zs ++ post)) (same : d = z.polarity)
    (ma : z.hi.vertex ∈ x.all) : Start x τ c d zs (.ptr z.hi.vertex.addr) := by
  subst d
  intro y my _
  cases zs with
  | nil => simp at my
  | cons w ws =>
    obtain rfl : w = y := Option.some.inj my
    have eq := sv.order.adjacent l z w (ws++post) chain
    obtain ⟨ma,le,ge⟩ := high m (z:=z) (by simp [chain]) ma
    obtain ⟨pre,raw,cut⟩ := List.append_of_mem ma
    have ord := sv.sorted z.polarity
    rw [cut] at ord
    rw [←eq]
    refine ⟨pre,z.hi.vertex::raw,cut,rfl,?_,?_⟩
    · exact fun _ n _ => ((List.pairwise_append.mp ord).2.2 _ n _ List.mem_cons_self).trans_le le
    have stop : raw.filter (fun u => decide (Enabled x u ∧ (u.eval τ).1 < c.hi z)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u mu
      have k := ge u (by simp [cut,mu])
        ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ mu)
      simp [k.not_gt]
    rw [below,List.filter_cons,stop]
    split <;> simp

theorem next_start {word : Word} (sv : Survey x r g τ c)
    (chain : spine x = l ++ (z::zs ++ post))
    (at_ : AtEnd x τ d (c.hi z) word) : Start x τ c d zs word := by
  intro y my _
  cases zs with
  | nil => simp at my
  | cons w ws =>
    obtain rfl : w = y := Option.some.inj my
    have eq := sv.order.adjacent l z w (ws++post) chain
    obtain ⟨pre,raw,cut,p,left,right⟩ := at_
    rw [←eq]
    refine ⟨pre,raw,cut,p,left,?_⟩
    have stop : raw.filter (fun u => decide (Enabled x u ∧ (u.eval τ).1 < c.hi z)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u mu
      simp [(right _ mu).not_gt]
    rw [below,stop]
    decide

end DCH.Unified.Merger.PhysMergerFinal.Selective
