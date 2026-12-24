module
public import DCH.Unified.Merger.SpineBack.Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack DisjointCoreFront MergerCharges
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (values delivered Returned)

variable {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {q : Point}
  {side flip : Bool} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : Window}

theorem restore (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w)
    {qs rs H h} (done : Joined p qs rs H)
    (ready : ReadyAt p flip (values d J G u') (delivered I J q) H h f)
    (sep : (p.hull.heap (values d J G u') (delivered I J q) h).Disjoint f) :
    ∃ y base tab g, LiveGraph y r base g tab ∧ Logical y J G u' ∧ Bases d J y g ∧
      Incoming y tab w J G r g (p.hull.heap (values d J G u') (delivered I J q) h) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      workFront+workTP+(p.work rs (delivered I J q).length+1+w.work)+charge J y ≤
        k+C_back*units I J L := by
  obtain ⟨j,y,base,g,tab,scale,sp,b,placed,mask,slots,origins,hits,full,paths_,routes,loc,⟨fees⟩,renew⟩ :=
    a.rows _ _ _ done
  obtain ⟨_,one,first_⟩ := ready.tape
  obtain ⟨t,_,two,second_⟩ := sp.read done a.isolated a.toStages
  have eq := sameCore (Hull.split_strip first_ one) (Hull.split_strip second_ two)
  subst j
  have sub := dirtySub paths_.lanes paths_.paths
  have layout := b.tagged (t.move (by
    intro d i m
    have n : i ∈ nodes y d := by rw [(b.relabel d).1];exact m
    exact (Hull.tracks b.layout placed d n).trans ((Wipe.off (h:=h) (vs:=w.touched) (by
      intro hit
      obtain ⟨u,mu,addr⟩ := List.mem_map.mp hit
      exact nodeOff b.layout d n (addr ▸ areaCache (sub mu)))).symm.trans
      (unmasked mask (nodeOff b.layout d n))).symm))
  have ok := (b.ready a.edit).2.1
  have mounted := Hull.publishPlacement b.layout placed
  obtain ⟨order,stable⟩ := b.names.order a.edit
  have graph := layout.graph ok
  rw [a.root] at graph
  have live : LiveGraph y r _ _ tab := ⟨graph,mounted,slots,origins,hits⟩
  have logic := b.index.logical done a.logic.cert renew layout ok a.edit.pivot.2.2.2 hits full order
    (rimSplice a.edit b.arcs)
  have geo : ∀ᶠ t in levels, ∃ c, Geometry t (painted t I K) a.old a.prior c := by
    obtain ⟨_,_,_,_,witness⟩ := a.fringe
    filter_upwards [witness] with t proof
    obtain ⟨_,_,_,_,_,geom,_⟩ := proof
    exact ⟨_,geom⟩
  obtain ⟨_,model⟩ := (models logic).exists
  have ports := carry a.siteFrame done sp b.layout mask live model paths_.order sub
  have entry := paths_.ready ports a.hand geo b.layout mask live
  have norm := commute (h:=h) b.layout sub
  change w.clean _ = p.hull.heap _ _ (w.clean h) at norm
  rw [←norm] at entry
  refine ⟨y,_,tab,_,live,logic,⟨?_,a.dir.2,b.base⟩,⟨routes,entry⟩,stable,?_⟩
  · intro z mz n
    obtain ⟨_,lk,_⟩ := a.dir.1 z mz
    rw [←entry.keys,Window.clean,Wipe.keys] at n
    exact sep _ (Finmap.mem_keys.mp n) (Finmap.mem_of_lookup_eq_some lk)
  have paid := settlement a.edit done (schedule_bound a.edit a.events)
    (fees.includeRefresh (chargeSites live paths_.order a.stored) (localWork loc logic paths_.paths))
  rw [a.price]
  unfold charge
  omega

end DCH.Unified.Merger.SpineBack
