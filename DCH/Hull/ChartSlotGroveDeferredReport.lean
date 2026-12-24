module

public import DCH.Hull.ChartSlotGroveDeferredLoop
import Mathlib.Tactic

/-! The untouched prefix and suffix contain precisely the old surviving vertices. Every visited live cell lies between those lists and is returned in order, even across many replacement packets. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

structure Edges (S : Finset Point) (p : Point) (X A B : List Cell) : Prop where
  old : ∀x∈A++B,x.point∈UpperChain S
  keep : ∀x∈X,x.point≠p → x∈A++B

theorem separate (now : At d J T node (A++Y++B)) (x y : Cell) (hx : x∈A++B)
    (hy : y∈Y) : x.point≠y.point := by
  have nd := distinct now
  rw [List.map_append,List.map_append] at nd
  obtain ⟨ab,_,last⟩ := List.nodup_append.mp nd
  rcases List.mem_append.mp hx with ha|hb
  · exact (List.nodup_append.mp ab).2.2 _ (List.mem_map_of_mem ha) _
      (List.mem_map_of_mem hy)
  exact Ne.symm (last _ (List.mem_append_right _ (List.mem_map_of_mem hy)) _
    (List.mem_map_of_mem hb))

theorem edges (before : At d H S node X) (now : At d J (S.erase p) node (A++R++B))
    (live : R.map Cell.point=packet S p) (keep : ∀x∈X,x.point≠p → x∈A++R++B) :
    Edges S p X A B := by
  constructor
  · intro x hx
    by_contra off
    have pos : x∈A++R++B := by simp only [List.mem_append] at *;tauto
    have top : x.point∈UpperChain (S.erase p) := by
      rw [←now.hull.points];exact List.mem_map_of_mem pos
    have surf : x.point∈packet S p := List.mem_filter.mpr ⟨top,decide_eq_true off⟩
    rw [←live] at surf
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp surf
    exact separate now x y hx hy eq.symm
  intro x hx ne
  rcases List.mem_append.mp (keep _ hx ne) with hr|hb
  · rcases List.mem_append.mp hr with ha|hy
    · exact List.mem_append_left _ ha
    have fresh : x.point∈packet S p := by rw [←live];exact List.mem_map_of_mem hy
    have old : x.point∈UpperChain S := by rw [←before.hull.points];exact List.mem_map_of_mem hx
    exact False.elim (of_decide_eq_true (List.mem_filter.mp fresh).2 old)
  exact List.mem_append_right _ hb

theorem Edges.exact (cut : Edges S p X A B)
    (before : At d H S node X) (post : At d J T node (A++Y++B))
    (sub : T⊆S.erase p) :
    Y.map Cell.point=JoinDelete.newlyVisible S T := by
  let f := fun q : Point => decide (q∉UpperChain S)
  have gone (Z : List Cell) (in_ : Z⊆A++B) : (Z.map Cell.point).filter f=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq bad
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    exact of_decide_eq_true bad (cut.old _ (in_ hy))
  have all_ : (Y.map Cell.point).filter f=Y.map Cell.point := by
    apply List.filter_eq_self.mpr
    intro q hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    apply decide_eq_true
    intro old
    rw [←before.hull.points] at old
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp old
    have on_ : y.point∈UpperChain T := by
      rw [←post.hull.points];exact List.mem_map_of_mem (by simp [hy])
    have ne : z.point≠p := by
      rw [eq];exact (Finset.mem_erase.mp (sub (upperVertices_subset _ (mem_upperChain.mp on_)))).1
    exact separate post z y (cut.keep _ hz ne) hy eq
  change _=(UpperChain T).filter f
  rw [←post.hull.points,List.map_append,List.map_append,List.filter_append,List.filter_append,
    gone A (fun _ h => List.mem_append_left _ h),gone B (fun _ h => List.mem_append_right _ h),
    all_,List.nil_append,List.append_nil]

theorem Edges.live (cut : Edges S p X A B) (post : At d J T node (A++Y++B))
    (same : UpperChain S=UpperChain (S ∩ L))
    (visited : ∀x∈Y,x.point∈L) : UpperChain T=UpperChain (T ∩ L) := by
  have cl := JoinDelete.closure_eq_of_vertices_live
    (show T ∩ L⊆T from Finset.inter_subset_left) (by
      intro q hq
      have on_ := mem_upperChain.mpr (mem_vertexFinset.mp hq)
      refine Finset.mem_inter.mpr ⟨upperVertices_subset _ (mem_upperChain.mp on_),?_⟩
      rw [←post.hull.points] at on_
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp on_
      by_cases mid : x∈Y
      · exact visited x mid
      have side : x∈A++B := by simp only [List.mem_append] at *;tauto
      have top := cut.old _ side
      rw [same] at top
      exact (Finset.mem_inter.mp (upperVertices_subset _ (mem_upperChain.mp top))).2)
  have vs : vertexFinset T=vertexFinset (T ∩ L) := by
    ext q;simp only [mem_vertexFinset,upperVertices,cl]
  unfold UpperChain
  rw [vs]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
