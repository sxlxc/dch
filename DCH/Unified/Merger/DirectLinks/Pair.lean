module

public import DCH.Unified.Merger.DirectLinks.Fresh
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Paint
def both : Code := .seq 8 (enter.toRoutine 8) (.seq 8 loop
  (.seq 8 (swap.toRoutine 8) (.seq 8 loop (reset.toRoutine 8))))

structure Painted (raw h : Rows 10) (xs ys : List Site) : Prop where
  left : Marks raw h .nil xs
  right : Marks raw h .nil ys
  keys : h.keys = raw.keys
  other : ∀ i, i ∉ addresses (xs ++ ys) → h.lookup i = raw.lookup i

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {s : State} {h f : Rows 10} {xs ys : List Site}

theorem both_runs (fresh : Fresh d dir I loc phi h xs ys)
    (heap : s.heap = h ∪ f) (top : s.reg 9 = .ptr dir) :
    ∃ t g, both.Runs s t (25*(xs.length+ys.length)+51) s.size ∧ t.heap = g ∪ f ∧
      Painted h g xs ys ∧ t.reg 10 = front xs ∧ t.reg 11 = front ys ∧
      t.reg 19 = Search.front (I.visible.map loc.locate) ∧ t.reg 8 = .nil ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨w,z,hd,a,b⟩ := fresh.streams
  obtain ⟨u,go,hu,cur,prev,node,leaf,x,y,vis,lf,nd,nil,root,packet⟩ :=
    enter_runs fresh hd heap top
  have eq : addresses (xs ++ ys) = addresses xs ++ addresses ys := List.flatMap_append
  have unique := fresh.unique
  rw [eq] at unique
  obtain ⟨nl,nr,dis⟩ := List.nodup_append.mp unique
  have away := fresh.away
  unfold Away at away
  simp only [eq,List.mem_append,not_or] at away
  have ax : Away xs := fun a m => ⟨(away a (.inl m)).1.1,(away a (.inl m)).2.1⟩
  have ay : Away ys := fun a m => ⟨(away a (.inr m)).1.2,(away a (.inr m)).2.2⟩
  obtain ⟨v,j,one,hv,l,save,k,untouched⟩ :=
    loop_runs a nl ax (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩) (hu.trans heap) cur node leaf nil
  rw [prev] at l
  have av : Available h j ys := by
    intro c m
    obtain ⟨ma,mc⟩ := Merge.in_addresses _ m
    obtain ⟨⟨nn,_⟩,ll,_⟩ := away c (.inr m)
    exact ⟨untouched _ (fun t => dis _ t _ ma rfl),untouched _ (fun t => dis _ t _ mc rfl),
      untouched _ nn,untouched _ ll⟩
  let p := (((v.put 10 (front ys)).put 11 .nil).put 12 (start Site.node z ys)).put
    13 (start Site.leaf .nil ys)
  have flip : (swap.toRoutine 8).Runs v p 7 v.size :=
    (Step.sound _ _ (by simp +decide [swap,Step.seqList,Step.exec,p,Store.put,
      save 18 (by decide),save 20 (by decide),save 21 (by decide),y,nd,lf])).1
  obtain ⟨q,g,two,hq,r,keep,keys,other⟩ :=
    loop_runs (s:=p) b nr ay av hv rfl rfl rfl
      (by simp +decide [p,Store.put,save 8 (by decide),nil])
  let t := (q.put 10 (front xs)).put 11 (front ys)
  have load : (reset.toRoutine 8).Runs q t 3 q.size :=
    (Step.sound _ _ (by simp +decide [reset,Step.exec,t,Store.put,keep 17 (by decide),
      keep 18 (by decide),p,save 17 (by decide),save 18 (by decide),x,y])).1
  have su := go.output_size
  have sv := one.output_size
  have sp := flip.output_size
  have sq := two.output_size
  refine ⟨t,g,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8 flip
    (Routine.seq_runs 8 two load)))).mono (by omega) (by omega),hq,
    ⟨l.move (fun _ m => other _ (fun j => dis _ m _ j rfl)),r,keys.trans k,?_⟩,
    rfl,rfl,?_,?_,?_,?_⟩
  · intro i m
    rw [eq,List.mem_append,not_or] at m
    exact (other _ m.2).trans (untouched _ m.1)
  · exact (keep 19 (by decide)).trans ((save 19 (by decide)).trans vis)
  · exact (keep 8 (by decide)).trans ((save 8 (by decide)).trans nil)
  · exact (keep 9 (by decide)).trans ((save 9 (by decide)).trans root)
  · exact (keep 0 (by decide)).trans ((save 0 (by decide)).trans packet)

end Paint

end DCH.Unified.Merger.DirectLinks
