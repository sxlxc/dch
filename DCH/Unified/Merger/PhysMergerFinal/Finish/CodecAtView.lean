module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecView
import Mathlib.Tactic

/-! The physical memory after decoding neighbors supplies the view required by the front routine. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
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

open SpineCore.Extract DisjointCoreFront
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}


open DCH.JoinDelete.Physical (Directory)
variable {dir : Directory} {k : ℕ} {p : Point}

theorem projectedGeometry (graph : Graph x root base) (mask : Packed D h g)
    (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    {τ A c} (a : SpineCore.Geometry τ A x h c) : SpineCore.Geometry τ A x g c := by
  have cache (v) (m : v ∈ x.all) : g.lookup v.cache = h.lookup v.cache :=
    mask.keep (off_area graph loc
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))
  have site (z) (m : z ∈ x.both) (i) (n : i ∈ z.ids) : g.lookup i = h.lookup i :=
    mask.keep (off_area graph loc
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,n⟩)))
  refine ⟨a.order,a.bounds,?_,?_,?_⟩
  · intro d P v mv pin range forward
    rw [cache _ (inAll mv)]
    exact a.pins d P _ mv pin range forward
  · intro z m o mo
    rw [site z m o.addr (by simp [SiteData.ids,show z.owner = some o from mo])]
    exact a.owners _ m _ mo
  intro v m
  rw [cache _ m]
  exact a.assigned _ m

theorem atView (a : AtGraph dir root I K u k h x) (mask : Packed D h g)
    (sub : ∀ i, D i → Deep x i) (_links : Rows x root h)
    (off : ∀ {b a lo hi}, DisjointCoreFront.Neighbors x b a lo hi → a.pivot.addr = u p →
      ∀ v ∈ [lo,a.pivot,hi], ¬D v.addr) :
    AtView dir root I K u k g x p := by
  have old := a
  obtain ⟨base,tab,outer,live,_,_,_,ov,hdr⟩ := a
  obtain ⟨proj,packed⟩ := Packed.exists_heap D outer
  have loc := fun i m => (sub i m).addr
  have inside (i) (m : D i) : Interior x i := sub i m
  refine ⟨⟨h,old,mask.keys,fun _ _ _ => projectedGeometry live.graph mask loc⟩,
    ⟨_,_,_,(projectedGraph live sub inside packed).1,projectedOverlay live ov loc packed mask⟩,
    ?_,?_⟩
  · refine (mask.keep ?_).trans hdr
    intro yes
    exact (List.nodup_cons.mp live.graph.unique).1
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (loc _ yes)))))
  intro b a lo hi near eq w mw
  rintro ⟨r,rd,tag⟩
  rw [mask.keep (off near eq w mw)] at rd
  exact plain_tag live ov (inAll (anchor_lane near mw)) ⟨_,rd,tag⟩

theorem neighbor_view (a : AtGraph dir root I K u k h x)
    (lay : HistoricalLayout x root I K u h) (ends : TaggedCuts x)
    (eq : x.lane d = pre ++ l::v::r::tail) (addr : v.addr = u p)
    (off : ¬Deep x v.addr) (mask : Packed (peeled x l r) h g) :
    AtView dir root I K u k g x p := by
  apply atView a mask (fun _ m => m.1) (of_layout lay ends)
  intro b a lo hi near hit w mw
  obtain ⟨_,_,span⟩ := near.span
  obtain ⟨old,rd,L,R,_⟩ := pivot_row lay eq
  obtain ⟨new,lk,L',R',_⟩ := pivot_row lay span
  have same := hit.trans addr.symm
  rw [same] at lk
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mw
  rcases mw with rfl|rfl|rfl
  · exact fun m => m.2.1 (Word.ptr.inj (L'.symm.trans L))
  · exact fun m => off (same ▸ m.1)
  exact fun m => m.2.2 (Word.ptr.inj (R'.symm.trans R))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
