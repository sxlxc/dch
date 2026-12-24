module

public import DCH.Merger.MovingCutArray
public import DCH.Merger.SplicePieces
import Mathlib.Tactic

/-! A contiguous new-vertex window has the same roof and the same clipped
roof as the whole new chain throughout its horizontal extent. This allows
the replacement array to contain only the affected inputs and its guards. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

private theorem append_keeps_edge (L R : List Point) {e : Edge} (mem : e∈edges L) (cross : e.l≠e.r) :
    e∈edges (L++R) := by
  induction L using edges.induct with
  | case1 => simp [edges] at mem
  | case2 a => have same : e=⟨a,a⟩ := by simpa [edges] using mem
               exact (cross (same ▸ rfl)).elim
  | case3 a b L ih =>
    rcases List.mem_cons.mp mem with rfl|ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht)

private theorem prepend_keeps_edge (L R : List Point) {e : Edge} (mem : e∈edges R) : e∈edges (L++R) := by
  cases R with
  | nil => simp [edges] at mem
  | cons a as => rw [edges_append]; exact List.mem_append_right _ mem

theorem window_canonical {T : Finset Point} {L P R : List Point} (global : UpperChain T=P++L++R) :
    UpperChain L.toFinset=L := by
  have subset : (L.toFinset : Set Point) ⊆ T := fun v hv => upperVertices_subset _ (mem_upperChain.mp (global ▸
    List.mem_append_left R (List.mem_append_right P (List.mem_toFinset.mp hv))))
  have valid : ∀ v ∈ L, v ∈ upperVertices T := fun v hv => mem_upperChain.mp (global ▸
    List.mem_append_left R (List.mem_append_right P hv))
  have sort := upperChain_increasing T
  rw [global] at sort
  apply Eq.symm
  apply BaseChain.canonical
  refine ⟨(List.pairwise_append.mp (List.pairwise_append.mp sort).1).2.1,?_,fun _ => List.mem_toFinset.symm⟩
  intro v
  exact ⟨fun h => upperVertex_persists (upperClosure_mono subset) (valid v h) (List.mem_toFinset.mpr h),
    fun h => List.mem_toFinset.mp (upperVertices_subset _ h)⟩

theorem window_height {T : Finset Point} {L P R : List Point} (global : UpperChain T=P++L++R)
    {x : ℝ} (range : Spans L x) : roof L x=roof (UpperChain T) x := by
  have sort := upperChain_increasing T
  rw [global] at sort
  have localSort := (List.pairwise_append.mp (List.pairwise_append.mp sort).1).2.1
  obtain ⟨e,he,on⟩ := (graph_roof localSort (x,roof L x)).mpr ⟨range,rfl⟩
  rcases eq_or_ne e.l e.r with same|ne
  · have left := (edge_shape localSort he).1
    have vert := mem_upperChain.mp (global ▸ List.mem_append_left R (List.mem_append_right P left))
    have eq := Edge.at_left on (on.1.2.trans_eq (congrArg Prod.fst same).symm |>.antisymm on.1.1)
    have xi := congrArg Prod.fst eq
    exact (congrArg Prod.snd eq).trans ((RoofSite.vertex_height vert).trans (congrArg _ xi.symm))
  · have all := prepend_keeps_edge P (L++R) (append_keeps_edge L R he ne)
    rw [←List.append_assoc,←global] at all
    exact ((graph_roof (upperChain_increasing T) (x,roof L x)).mp ⟨e,all,on⟩).2

theorem clipped_window_height {T : Finset Point} {L P R : List Point} (global : UpperChain T=P++L++R)
    (H : Finset Shortcut) {x : ℝ} (range : Spans L x) :
    roof (UpperChain (discretize L.toFinset H)) x = roof (UpperChain (discretize T H)) x := by
  have canon := window_canonical global
  have span : Spans (UpperChain T) x := by
    obtain ⟨⟨a,ha,le⟩,⟨b,hb,ge⟩⟩ := range
    rw [global]
    exact ⟨⟨a,List.mem_append_left _ (List.mem_append_right _ ha),le⟩,b,List.mem_append_left _ (List.mem_append_right _ hb),ge⟩
  have baseSpan : Spans (UpperChain L.toFinset) x := by rwa [canon]
  rw [discretize_height baseSpan,discretize_height span]
  simp only [cap,canon,window_height global range]

end DCH.Merger.Overlay
