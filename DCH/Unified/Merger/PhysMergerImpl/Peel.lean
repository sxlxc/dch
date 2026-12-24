module

public import DCH.Unified.Merger.PhysMergerImpl.Isolate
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


/-- The source edit can keep both pointer chains in the frame. In
particular it cannot retire a search occurrence on the opposite side. -/
theorem Link.Rest.peel (rest : Rest d dir I loc phi side xs g)
    (rep : Resident d dir I loc phi g) :
    ∃ h y ys, g = h ∪ y ∧ h.Disjoint y ∧ Bypass.Paired h (source I (!side)) ys ∧
      Resident d dir I loc phi y ∧
      ∃ i, y.lookup dir = some (sideHeader side i xs ys) := by
  obtain ⟨i,x,h,ys,idx,chain,dis,free,eq⟩ := rest.parts
  obtain ⟨nf,nx⟩ := not_or.mp (mt Finmap.mem_union.mpr free)
  let row := sideHeader side i xs ys
  let y := x.insert dir row
  have sep : h.Disjoint y := fun a m k => (Finmap.mem_insert.mp k).elim
    (fun e => nf (e ▸ m)) (dis a m)
  have split : g = h ∪ y := by
    rw [eq]
    apply Finmap.ext_lookup
    intro a
    by_cases e : a = dir
    · subst a;rw [Finmap.lookup_insert,Finmap.lookup_union_right nf];unfold y;rw [Finmap.lookup_insert]
    rw [Finmap.lookup_insert_of_ne _ e]
    by_cases hit : a ∈ h
    · rw [Finmap.lookup_union_left hit,Finmap.lookup_union_left hit]
    rw [Finmap.lookup_union_right hit,Finmap.lookup_union_right hit]
    exact (Finmap.lookup_insert_of_ne _ e).symm
  have sub : Seed.Contains x y := by
    intro a r lk
    exact (Finmap.lookup_insert_of_ne _ (fun (e : a = dir) =>
      nx (e ▸ Finmap.mem_iff.mpr ⟨_,lk⟩))).trans lk
  have headerRow : y.lookup dir = some (sideHeader side i xs ys) := Finmap.lookup_insert _
  have field : sideHeader side i xs ys 0 = .ptr i := by
    cases side <;> simp [sideHeader,header,directoryRow]
  rw [split] at rep
  refine ⟨h,y,ys,split,sep,chain,⟨⟨i,x,_,idx,sub,headerRow,field⟩,fun q m z =>
    rep.away q m (Finmap.mem_union.mpr (.inr z)),?_⟩,i,headerRow⟩
  obtain ⟨a,b,band,index,ha,pa,hb,pb,core,row,rd,ptr,edges⟩ := rep.wired
  obtain rfl := Option.some.inj ((under sep headerRow).symm.trans ha)
  obtain rfl := Word.ptr.inj (field.symm.trans pa)
  have present : i ∈ x := idx.root_mem
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp present
  obtain rfl := Option.some.inj ((under sep (sub _ _ lk)).symm.trans hb)
  have follow (j k) (v : Row) (f : Fin 10) (read : x.lookup j = some v)
      (link : v f = .ptr k) (live : k ∈ h ∪ y) : k ∈ x := by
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
