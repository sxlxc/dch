module

public import DCH.Unified.Merger.DirectLinks.Boundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice
variable {d : Directory} {I : Inputs} {dir phi : ℕ} {loc : LocatorTable} {side : Bool}
    {p : Point} {L : List Point} {s : State} {h f : Rows 10} {pkt : Word}

theorem Spliced.account (post : Spliced d dir I loc side p L h f pkt s)
    (rep : DirectLocatorInv d dir I loc phi h) (edit : LegalReplace I side p L) (gone : p ∉ L) :
    ∃ live cs ls bs rs, Facts d I loc side p L h f s live cs ls bs rs ∧
      ∃ root, ∃ a : Site, a.point = p ∧ fieldAt h a.addr 5 = .ptr a.node ∧
      fieldAt h a.addr 6 = .ptr a.leaf ∧ Window h (loc.locate p) root pkt a ls rs s := by
  obtain ⟨root,xs,ys,a,chain,rest,ls,rs,k,bs,v,ma,rfl,split,sep,gap,keep,pair,len,dk,_,_,_,
    win,c,g,fresh,cs,ret,z,keys,res,size⟩ := post
  let src := fresh ∪ c.after g cs
  let live := src ∪ k
  have heap : s.heap = live ∪ f := res.heap.trans (rows_union_assoc ..).symm
  obtain ⟨sk,_⟩ := rows_disjoint_union_right.mp res.sep
  have sub : Seed.Contains live s.heap := fun _ _ l => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  have more : Seed.Contains src live := fun _ _ l =>
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l
  have part : Seed.Contains src s.heap := fun _ _ l => sub _ _ (more _ _ l)
  have inc : Seed.Contains (c.after g cs) src := fun _ _ l => under
    (fun _ m n => res.fresh _ m (Finmap.mem_keys.mp (z.sub cs (Finmap.mem_keys.mpr n)))) l
  have current {q : Point} {i : ℕ} := survives (q:=q) (i:=i) rep edit gone split v ma keep ret z keys res
  have surv (b) (m : b ∈ xs ++ ys) (ne : b.point ≠ a.point) : b.addr ∈ src.keys := by
    obtain ⟨r,_,l,y,_⟩ := v.old keep m
    have hit : b.point ∈ I.points := by
      rcases List.mem_append.mp m with m|m
      · exact Tie.side_in (d:=side) (v.left ▸ List.mem_map_of_mem m)
      exact Tie.side_in (d:=!side) (v.right ▸ List.mem_map_of_mem m)
    obtain ⟨_,lk,_⟩ := current hit ⟨r,l,y⟩ (.inl ne)
    exact Finmap.mem_of_lookup_eq_some lk
  obtain ⟨tail,head,safe,twin⟩ := boundary v rep.legal ma keep win ret inc part surv
  obtain ⟨raw,alloc,kg,unchanged⟩ := res.allocation
  have own (i) (m : i ∈ cs.map Cell.addr) : i ∈ fresh := by
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,l,_⟩ := alloc.rows _ u
    rw [← Finmap.mem_keys,kg];exact Finmap.mem_of_lookup_eq_some l
  have into : Seed.Contains fresh s.heap := fun _ _ l => sub _ _ (more _ _
    ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l))
  have path : Seed.Contains k s.heap := fun _ _ l => sub _ _ (under sk l)
  have sz := congrArg List.length alloc.points
  rw [List.length_map] at sz
  refine ⟨src,cs,ls,bs,rs,⟨part,?_,head,?_,win.bypassPrev,win.bypassNext,
    tail ▸ extendLinks res.links into,alloc.points,alloc.unique,?_,len.trans sz.symm,?_,safe,twin,
    alloc.based,⟨k,res.heap,res.sep,(rows_disjoint_union_right.mp dk).2,?_,pair⟩,?_,?_,?_⟩,
    root,a,rfl,(v.x.2 a ma).2.1,(v.x.2 a ma).2.2.1,win⟩
  · intro q m n
    obtain ⟨b,hb,eq,addr⟩ := v.published q m
    obtain ⟨r,_,l,y,_⟩ := v.old keep hb
    rw [addr] at l
    rw [eq] at y
    obtain ⟨u,rd,b⟩ := current (Tie.visible_point m) ⟨r,l,y⟩ (.inr ⟨rfl,n⟩)
    exact ⟨u,rd,b⟩
  · obtain ⟨_,_,pos,_,_,_,length⟩ := gap.cut
    exact Back.near pair (List.ne_nil_of_length_pos (length.symm ▸ pos)) path
  · intro i m eq
    have hr : Inside rest (fieldAt h a.addr 1) := v.after rep.legal ma (fun b mb _ => by
      obtain ⟨_,_,l,_⟩ := v.old keep (List.mem_append_left _ mb)
      exact Finmap.mem_of_lookup_eq_some l)
    rw [← win.nextNode,← eq] at hr
    rcases hr with e|⟨j,mj,x⟩
    · contradiction
    obtain rfl := Word.ptr.inj x
    exact res.fresh _ (own _ m) (Finmap.mem_keys.mp (keys.symm ▸ mj))
  · intro i m
    exact Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inl (own i m)))
  · obtain ⟨_,_,_,_,old,new,_⟩ := gap.cut
    rw [rows_union_card sk,split,rows_union_card sep,pair.card,gap.chain.card,old,new]
    dsimp only [src] at *
    simp only [List.length_append,List.length_cons,List.length_map];omega
  · rw [win.hullPrev,win.hullNext]
    apply remaining rep edit.exposed
    intro q m ne
    obtain ⟨b,mb,eq,addr⟩ := v.published q m
    rw [← addr]
    exact surv b mb (eq.symm ▸ ne)
  · intro absent
    rcases ret with ⟨_,eq,slot,_,_⟩|⟨m,_⟩
    · refine ⟨root,?_,win.core⟩
      obtain ⟨_,lk,_⟩ := v.rootRow
      have hit := Finmap.mem_of_lookup_eq_some ((keep _ (.inl rfl)).trans lk)
      have addr := Merge.in_addresses a (List.mem_append_left ys ma)
      have member : root ∈ (c.after g cs).keys := by
        rw [z.after_keys,keys,Finset.mem_erase,Finset.mem_erase,slot.addr,slot.cache]
        exact ⟨fun e => v.free (e.symm ▸ addr.1),fun e => v.free (e.symm ▸ addr.2),hit⟩
      obtain ⟨_,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp member)
      exact Finmap.mem_of_lookup_eq_some (inc _ _ l)
    exact (absent m).elim
  intro q m
  rcases Finset.mem_union.mp (pool edit rep.legal gone (Tie.visible_point m)) with old|new
  · by_cases eq : q = a.point
    · subst q
      obtain ⟨b,hb,e,addr⟩ := v.published _ edit.exposed
      obtain ⟨r,_,l,y,_⟩ := v.old keep hb
      rw [addr] at l
      rw [e] at y
      obtain ⟨_,k,t⟩ := current old ⟨r,l,y⟩ (.inr ⟨rfl,m⟩)
      exact ⟨_,_,k,t⟩
    have on : q ∈ xs.map Site.point ++ ys.map Site.point := by
      rw [v.left,v.right]
      obtain ⟨j,hj⟩ := Tie.side_cases old
      by_cases same : j = side
      · exact List.mem_append_left _ (same ▸ hj)
      exact List.mem_append_right _ ((show j = !side by revert same;cases j <;> cases side <;> decide) ▸ hj)
    rw [← List.map_append] at on
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp on
    obtain ⟨r,_,l,y,_⟩ := v.old keep mb
    obtain ⟨_,k,t⟩ := current old ⟨r,l,y⟩ (.inl eq)
    exact ⟨_,_,k,t⟩
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp (alloc.points.symm ▸ List.mem_toFinset.mp new :
    q ∈ cs.map Cell.point)
  obtain ⟨_,_,l,_⟩ := alloc.rows b mb
  obtain ⟨r,rd,low⟩ := unchanged _ _ l
  exact ⟨_,r,((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd),
    by rw [low _ (by decide),alloc.based _ mb];rfl⟩

end DCH.Unified.Merger.DirectLinks
