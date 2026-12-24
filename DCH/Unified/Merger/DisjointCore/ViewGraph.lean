module
public import DCH.Unified.Merger.DisjointCore.Live
public import DCH.Unified.Merger.DisjointCore.OwnedPoints
import Mathlib.Tactic

/-! A compressed placement has a scalar tag on some deep locators. The lower graph,
cache indexing and all geometry remain unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row)
open DisjointCoreFront
open scoped Classical

variable {h g base : Heap} {x : Data} {root i : ℕ} {row : Row} {tab : IncidentTable}

def Interior (x : Data) (i : ℕ) :=
  ∃ d pre p v q tail, x.lane d = pre ++ p::v::q::tail ∧ v.addr = i ∧
    p.shortcut ≠ none ∧ v.shortcut ≠ none ∧ q.shortcut ≠ none ∧
    p.shortcut = v.shortcut ∧ q.shortcut = v.shortcut

def scalarTag (g : Heap) (i : ℕ) := ∃ r, g.lookup i = some r ∧ r 7 = .scalar 1

def viewLoc (g : Heap) (i : ℕ) (row : Row) (u : IncidentRec) : Row :=
  Function.update (DisjointCore.pinned row u) 7 (if scalarTag g i then .scalar 1 else row 7)

theorem plainViewRow {u : IncidentRec} (plain : ¬scalarTag g i) :
    viewLoc g i row u = DisjointCore.pinned row u := by
  rw [viewLoc,ite_eq_right plain]
  exact Function.update_eq_self 7 (DisjointCore.pinned row u)

structure ViewPlacement (h g : Heap) (vs : Finset Loc) (tab : IncidentTable) : Prop where
  keys : g.keys = h.keys ∪ incidentIds vs tab
  fresh : ∀ v ∈ vs, (tab v).addr ∉ h
  inj : ∀ v ∈ vs, ∀ w ∈ vs, (tab v).addr = (tab w).addr → v = w
  rows : ∀ v ∈ vs, g.lookup (tab v).addr = some (incidentRow (tab v))
  loc : ∀ v ∈ vs, ∀ r, h.lookup v.addr = some r → g.lookup v.addr = some (viewLoc g v.addr r (tab v))
  cache : ∀ v ∈ vs, g.lookup v.cache = some (cached v)
  keep : ∀ i ∈ h, (∀ v ∈ vs, i ≠ v.addr ∧ i ≠ v.cache) → g.lookup i = h.lookup i

theorem ViewPlacement.old {vs : Finset Loc} (a : ViewPlacement h g vs tab) (m : i ∈ h) : i ∈ g :=
  Finmap.mem_keys.mp (a.keys.symm ▸ Finset.mem_union_left _ (Finmap.mem_keys.mpr m))

theorem ViewPlacement.size {vs : Finset Loc} (a : ViewPlacement h g vs tab) :
    g.keys.card = h.keys.card + vs.card := by
  rw [a.keys,Finset.card_union_of_disjoint,incidentIds,Finset.card_image_of_injOn]
  · exact fun v m w n e => a.inj v m w n e
  apply Finset.disjoint_left.mpr
  intro i m n
  obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp n
  exact a.fresh v k (Finmap.mem_keys.mp m)

structure ViewGraph (x : Data) (root : ℕ) (base g : Heap) (tab : IncidentTable) : Prop where
  graph : Graph x root base
  placed : ViewPlacement base g x.all.toFinset tab
  owners : ∀ v ∈ x.all, OwnerSlots x v (tab v)
  origins : Origins.Exact x tab
  hits : HitIndex x tab
  origin : ∃ q, LiveGraph x root base q tab ∧ ∀ i ∉ x.all.map Loc.addr, g.lookup i = q.lookup i
  interior : ∀ v ∈ x.all, scalarTag g v.addr → Interior x v.addr


theorem LiveGraph.clear (a : LiveGraph x root base g tab) {v : Loc} (m : v ∈ x.all) :
    ¬scalarTag g v.addr := by
  obtain ⟨_,_,rd,_,_,key⟩ := a.graph.baseRows m
  have lk := a.placed.loc _ (List.mem_toFinset.mpr m) _ rd
  rintro ⟨r,q,eq⟩
  rw [Option.some.inj (q.symm.trans lk),pinned,Function.update_of_ne (by decide),key] at eq
  cases m : v.shortcut <;> simp [optPtr,m] at eq

theorem LiveGraph.view (a : LiveGraph x root base g tab) : ViewGraph x root base g tab := by
  refine ⟨a.graph,⟨a.placed.keys,a.placed.fresh,a.placed.inj,a.placed.rows,?_,
    a.placed.cache,a.placed.keep⟩,a.owners,a.origins,a.hits,⟨g,a,fun _ _ => rfl⟩,
    fun _ m yes => (a.clear m yes).elim⟩
  intro v m r rd
  rw [plainViewRow (a.clear (List.mem_toFinset.mp m))]
  exact a.placed.loc _ m _ rd

instance : CoeOut (LiveGraph x root base g tab) (ViewGraph x root base g tab) := ⟨LiveGraph.view⟩

theorem ViewGraph.cover (a : ViewGraph x root base g tab) : g.keys = (x.liveIds root tab).toFinset := by
  rw [a.placed.keys,a.graph.cover,Data.liveIds,List.toFinset_append,incidentIds]
  ext i; simp [List.mem_map]

theorem ViewGraph.live (a : ViewGraph x root base g tab)
    (clear : ∀ v ∈ x.all, ¬scalarTag g v.addr) : LiveGraph x root base g tab := by
  refine ⟨a.graph,⟨a.placed.keys,a.placed.fresh,a.placed.inj,a.placed.rows,?_,
    a.placed.cache,a.placed.keep⟩,a.owners,a.origins,a.hits⟩
  intro v m r rd
  rw [←plainViewRow (clear _ (List.mem_toFinset.mp m))]
  exact a.placed.loc _ m _ rd


variable {d : Bool} {v : Loc} {c : Cut}

theorem ViewPlacement.internal (graph : Graph x root h) (a : ViewPlacement h g x.all.toFinset tab)
    (m : i ∈ x.all.map Loc.node ∨ i ∈ x.both.flatMap SiteData.ids)
    (lk : h.lookup i = some row) : g.lookup i = some row := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  refine (a.keep _ (Finmap.mem_of_lookup_eq_some lk) ?_).trans lk
  intro w q
  have n := List.mem_toFinset.mp q
  have off (k) (l : k ∈ x.all.map Loc.addr ++ x.all.map Loc.cache) : i ≠ k := by
    rcases m with e|e
    · exact (nd.2.1.1.2.2 _ l _ e).symm
    exact (nd.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _ l)) _ e).symm
  exact ⟨off _ (List.mem_append_left _ (List.mem_map_of_mem n)),
    off _ (List.mem_append_right _ (List.mem_map_of_mem n))⟩

theorem ViewGraph.cut_keep {x : Data} {h g : Heap} {tab : IncidentTable}
    (live : ViewGraph x root h g tab) {i : ℕ} {row : TieBookWrapper.Row}
    (m : i ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids) (rd : h.lookup i = some row) :
    g.lookup i = some row := by
  refine (live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) ?_).trans rd
  intro v n
  have off := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.2
  have ne := fun j z => (off j z _ m).symm
  have k := List.mem_toFinset.mp n
  exact ⟨ne _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k))),
    ne _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem k)))⟩

theorem ViewGraph.cut_points (a : ViewGraph x root h g tab) (m : c ∈ x.cuts d) :
    g.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    g.lookup c.right.cache = some (cutPointRow c.right.point) := by
  have mem (i) (n : i ∈ c.ids) : i ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨_,Cut.both m,n⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨l,u,_⟩ := (a.graph.lanes d).cut i hi
  exact ⟨a.cut_keep (mem _ (by simp [Cut.ids])) l,a.cut_keep (mem _ (by simp [Cut.ids])) u⟩

end DCH.Unified.Merger.DisjointCore
