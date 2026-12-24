module

public import DCH.Unified.Merger.PhysMergerImpl.Resident
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical


open MergerInit (source)
open Link

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {h g : Rows 10}
    {side : Bool} {xs : List ℕ}

theorem Link.Rest.resident (rest : Rest d dir I loc phi side xs g)
    (rep : PhysRep d dir I loc phi (h ∪ g)) (sep : h.Disjoint g)
    (chain : Bypass.Paired h (source I side) xs) : Resident d dir I loc phi g := by
  obtain ⟨i,x,u,ys,idx,pair,dis,free,eq⟩ := rest.parts
  have sub : Seed.Contains x g := by
    rw [eq]
    intro a r lk
    have rd := under dis lk
    exact (Finmap.lookup_insert_of_ne _ (fun (e : a = dir) =>
      free (e ▸ Finmap.mem_iff.mpr ⟨_,rd⟩))).trans rd
  have headerRow : g.lookup dir = some (sideHeader side i xs ys) := eq ▸ Finmap.lookup_insert _
  have field : sideHeader side i xs ys 0 = .ptr i := by
    cases side <;> simp [sideHeader,header,directoryRow]
  refine ⟨⟨i,x,_,idx,sub,headerRow,field⟩,fun q m z =>
    rep.away q m (Finmap.mem_union.mpr (.inr z)),?_⟩
  obtain ⟨a,b,band,index,ha,pa,hb,pb,core,row,rd,ptr,edges⟩ := rep.wired
  obtain rfl := Option.some.inj ((under sep headerRow).symm.trans ha)
  obtain rfl := Word.ptr.inj (field.symm.trans pa)
  have present : i ∈ x := idx.root_mem
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp present
  obtain rfl := Option.some.inj ((under sep (sub _ _ lk)).symm.trans hb)
  have follow (j k) (v : Row) (f : Fin 10) (read : x.lookup j = some v)
      (link : v f = .ptr k) (live : k ∈ h ∪ g) : k ∈ x := by
    rcases idx.closed_ptrs _ _ read _ _ link with m|⟨q,m,e⟩
    · exact m
    exact (rep.away _ m (e ▸ Finmap.mem_keys.mpr live)).elim
  have mem := follow _ _ _ _ lk pb (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨v,rv⟩ := Finmap.mem_iff.mp mem
  obtain rfl := Option.some.inj ((under sep (sub _ _ rv)).symm.trans rd)
  refine ⟨_,_,band,i,headerRow,field,sub _ _ lk,pb,core,_,sub _ _ rv,ptr,?_⟩
  intro p m
  obtain ⟨tag,onSide,c,atp,data,how⟩ := edges p m
  obtain ⟨w,lw,_⟩ := idx.locator_base p m
  rw [← atp] at lw
  obtain same := Option.some.inj ((under sep (sub _ _ lw)).symm.trans data.victim)
  rw [same] at lw
  have cache := follow _ _ _ _ lw data.data data.live
  obtain ⟨z,hz⟩ := Finmap.mem_iff.mp cache
  have outside : c.parent ∉ h := by
    intro hit
    have parent := data.parent
    rw [Finmap.lookup_union_left hit] at parent
    exact sep _ (chain.safe _ _ parent _ _ data.target) (Finmap.mem_of_lookup_eq_some (sub _ _ lw))
  refine ⟨tag,onSide,c,atp,⟨(Finmap.lookup_union_right outside).symm.trans data.parent,
    sub _ _ lw,data.target,data.data,Finmap.mem_of_lookup_eq_some (sub _ _ hz),
    data.distinct,data.left,data.right⟩,how⟩

end DCH.Unified.Merger.PhysMergerImpl
