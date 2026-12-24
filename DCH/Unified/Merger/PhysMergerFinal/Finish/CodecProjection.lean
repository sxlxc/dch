module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecNeighbors
import Mathlib.Tactic

/-! Projection commutes with the spine overlay. All spine, cut endpoint, owner, and cache rows are outside the locator mask. -/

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

open SpineCore.Extract
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}

theorem off_area (graph : Graph x root base) (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (mem : i ∈ Extract.area x) : ¬D i := by
  intro m
  have atLoc := loc i m
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have pair := List.mem_append_left (x.all.map Loc.cache) atLoc
  have lane := List.mem_append_left (x.all.map Loc.node) pair
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · exact nd.2.1.1.1.2.2 _ atLoc _ m rfl
    exact nd.2.1.2.2 _ lane _ m rfl
  exact nd.2.2.2 _ (List.mem_append_left _ lane) _ m rfl

theorem projectedMask (live : LiveGraph x root base outer tab)
    (ov : SpineOverlay x outer logical) (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (old : Packed D outer g) (mask : Packed D logical actual) :
    Mask g actual (schedule x) := by
  refine ⟨by rw [mask.keys,old.keys,ov.keys],?_⟩
  intro i r rd
  rw [old.lookup] at rd
  obtain ⟨row,lk,rfl⟩ := Option.map_eq_some_iff.mp rd
  by_cases yes : D i
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (loc _ yes)
    exact ⟨_,mask.read (loc_read live ov mv lk),fun _ => .inl rfl⟩
  rw [compress_keep yes]
  obtain ⟨t,read,fields⟩ := ov.rows _ _ lk
  exact ⟨_,(mask.keep yes).trans read,by rw [old.keys];exact fields⟩

theorem projectedOverlay (live : LiveGraph x root base outer tab)
    (ov : SpineOverlay x outer logical) (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (old : Packed D outer g) (mask : Packed D logical actual) :
    SpineOverlay x g actual := by
  have cache (v) (m : v ∈ x.all) : actual.lookup v.cache = logical.lookup v.cache :=
    mask.keep (off_area live.graph loc
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))
  have site (z) (m : z ∈ x.both) (i) (n : i ∈ z.ids) : actual.lookup i = logical.lookup i :=
    mask.keep (off_area live.graph loc
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,n⟩)))
  refine ⟨projectedMask live ov loc old mask,ov.nonempty,ov.streams,?_,?_,?_,?_⟩
  · intro pre z post span
    have m : z ∈ spine x := by simp [span]
    rw [site z ((Init.spine_scan x).sub m) z.addr (by simp [SiteData.ids])]
    exact ov.links _ _ _ span
  · intro d c mc
    obtain ⟨a,b,br,_,rd,e⟩ := ov.endpoints d c mc
    have m : c ∈ x.cuts false ++ x.cuts true := by cases d <;> simp [mc]
    exact ⟨a,b,br,_,(mask.keep (off_area live.graph loc (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,List.mem_cons_self⟩))))).trans rd,e⟩
  · intro v mv
    rw [cache v mv];exact ov.caches _ mv
  filter_upwards [ov.geometry] with τ geo
  intro A cert
  obtain ⟨c,a⟩ := geo A cert
  refine ⟨c,a.order,a.bounds,?_,?_,?_⟩
  · intro d P v mv pin range forward
    rw [cache _ (inAll mv)]
    exact a.pins d P _ mv pin range forward
  · intro z m o mo
    rw [site z m o.addr (by simp [SiteData.ids,show z.owner = some o from mo])]
    exact a.owners _ m _ mo
  intro v m
  rw [cache _ m]
  exact a.assigned _ m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
