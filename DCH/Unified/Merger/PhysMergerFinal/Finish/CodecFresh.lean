module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPacketHull
import Mathlib.Tactic

/-! Run the packet index and scalar pass directly on the compressed heap. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

theorem isolate {w : Heap} {M : ℕ → Prop} (packed : Packed M h g) (part : Split h w f)
    (inside : ∀ i, M i → i ∈ w) :
    ∃ z, Split g z f ∧ Packed M w z := by
  obtain ⟨z,p⟩ := Packed.exists_heap M w
  have unchanged : Packed M f f := by
    refine ⟨fun i => ?_⟩
    cases rd : f.lookup i with
    | none => rfl
    | some row =>
      have off : ¬ M i := fun hit => part.sep _ (inside _ hit) (Finmap.mem_of_lookup_eq_some rd)
      exact congrArg some (compress_keep off).symm
  rw [part.eq] at packed
  exact ⟨z,⟨packed.unique (p.merge unchanged),fun _ m => part.sep _ (p.mem.mp m)⟩,p⟩

structure Fresh (D : Directory) (x : Data) (lo p hi : Loc) (d : Bool) (pkt : List Point)
    (f : Heap) (t : Store R_win 10) : Prop where
  result : ∃ k z, ∃ vs : List Loc, ∃ e,
    Split t.heap z f ∧ Packed (fun i => i ∈ vs.map Loc.addr) k z ∧
    k.keys.card = 4 * pkt.length ∧ vs.map Loc.point = packet false d pkt ∧
    (∃ raw : List Loc, vs = raw.map (assigned x lo p hi)) ∧
    PacketFields k d vs ∧ Tagged k vs (fun _ _ => none) ∧ Assets k vs ∧
    PacketChart k vs ∧ (∀ v ∈ vs, ∀ w ∈ vs, v.node ≠ w.addr) ∧
    Ends (mainBank {t with heap := k ∪ f}) k (vs.map Loc.addr) (vs.map Loc.node) e ∧
    (mainBank t).reg 8 = .nil ∧
    ∀ v ∈ vs, v.incident = none ∧ v.base = InitLane.baseOf D v.point ∧ BlankRim k v

theorem floodBuilt_runs (x : Data) (lo hi : Loc) {s : Store R_win 10}
    (made : Built D pkt a.pivot.side f (mainBank s)) :
    ∃ t, (flood.bank spare).Runs s t (8*pkt.length+7) s.size ∧
      t.heap.keys = s.heap.keys ∧
      (∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)) ∧
      Fresh D x lo a.pivot hi a.pivot.side pkt f t := by
  obtain ⟨v,rows,res,idx⟩ := made
  obtain ⟨k,sp,sz,sub⟩ := idx.basic.frame rows
  obtain ⟨vs,ads,ys,pts,cache,_,acc,bk,order,blank⟩ := idx.rows
  obtain ⟨e,ends⟩ := acc.ends (t:=mainBank s) bk order res.head sub
  obtain ⟨la,na,pa⟩ := packed_maps acc.len
  rw [← na,← la] at ends
  let us := packed vs ads
  have tag := packet_tagged acc bk order sp
  have assets := packet_assets rows acc bk order sp
  have nd := pair_unique tag.nd (by rw [la];exact acc.locators) (fun _ m _ n => packet_separate acc m n)
  have top : s.reg (win 34) = TaggedLane.after us := by
    have eq : TaggedLane.after us = front (us.map Loc.node) := by cases us <;> rfl
    rw [eq,show us.map Loc.node = ads from na]
    exact res.head.trans acc.start
  have path : Tagged s.heap us (fun _ _ => none) := tag.embed sp
  obtain ⟨actual,run,g,done_,mask,keep⟩ := flood_runs (winnerWord x lo a.pivot hi) path nd
    (fun _ m => Finmap.mem_of_lookup_eq_some (sp.read (Finmap.mem_iff.mp (assets.loc m)).choose_spec)) top
  let t : Store R_win 10 := ⟨actual.reg,g⟩
  have result : Committed s.heap t.heap (winnerWord x lo a.pivot hi) us := done_
  obtain ⟨w,part,keys,frame⟩ := result.frame sp (fun _ m => assets.loc m)
  have tagged := tag.move frame.nodes
  have len : us.length = pkt.length := by simpa [packet] using congrArg List.length (pa.trans pts)
  rw [len] at run
  let marked := (us.map (assigned x lo a.pivot hi)).map unpin
  have n : marked.map Loc.node = us.map Loc.node := by unfold marked;rw [List.map_map,List.map_map];rfl
  have l : marked.map Loc.addr = us.map Loc.addr := by unfold marked;rw [List.map_map,List.map_map];rfl
  have p : marked.map Loc.point = us.map Loc.point := by unfold marked;rw [List.map_map,List.map_map];rfl
  obtain ⟨z,part',flooded⟩ := isolate mask part (fun i hit => by
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hit
    exact Finmap.mem_of_lookup_eq_some (frame.locs _ mw).choose_spec.2)
  refine ⟨actual,run,mask.keys.trans result.keys,keep,⟨w,z,marked,e,part',by rw [l];exact flooded,
    by rw [keys];exact sz,p.trans (pa.trans pts),⟨us.map unpin,by unfold marked;rw [List.map_map,List.map_map];rfl⟩,
    ?_,?_,unpin_assets (frame.assets assets),?_,?_,?_,
    (keep 8 (by decide)).trans res.index.nil,?_⟩⟩
  · refine ⟨by rw [l,la];exact acc.locators,?_,?_,?_,?_⟩
    · rw [l,la];exact packet_links acc bk result part
    rotate_left
    ·
      intro v mv
      obtain ⟨_,mv',rfl⟩ := List.mem_map.mp mv
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv'
      obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
      obtain ⟨_,_,_,_,_,_,_,side,virt⟩ := cache q mq
      obtain ⟨lk,off,out⟩ := acc.caches q mq
      have read := book_same bk lk (fun z mz e => off (e.symm ▸ List.mem_map_of_mem
        (List.mem_reverse.mp (by rw [← order];exact List.mem_map_of_mem mz) : z.1 ∈ vs)))
      have keep := result.away q.cache (by rw [la];exact off)
      exact ⟨side,virt,unframe part (keep.trans read) out⟩
    · intro v mv
      obtain ⟨_,mv',rfl⟩ := List.mem_map.mp mv
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv'
      obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
      obtain ⟨_,lk,_,_,_,blank₈,blank₉,_⟩ := cache q mq
      obtain ⟨_,rd,eq⟩ := book_keep bk lk
      obtain ⟨_,src,dst⟩ := result.locs _ mu
      cases Option.some.inj (src.symm.trans rd)
      exact ⟨_,unframe part dst (acc.locOut q mq),(eq 8 (by decide)).trans blank₈,
        (eq 9 (by decide)).trans blank₉⟩
    intro v mv
    obtain ⟨_,mv',rfl⟩ := List.mem_map.mp mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv'
    obtain ⟨_,node,ptr5⟩ := packed_node acc.paired mu
    obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
    obtain ⟨_,lk,ptr,base,side,_⟩ := cache q mq
    cases Option.some.inj (node.symm.trans lk)
    obtain ⟨_,rd,eq⟩ := book_keep bk lk
    obtain ⟨_,src,dst⟩ := result.locs _ mu
    cases Option.some.inj (src.symm.trans rd)
    exact ⟨_,unframe part dst (acc.locOut q mq),(eq 2 (by decide)).trans ptr,
      (eq 0 (by decide)).trans base,(eq 4 (by decide)).trans side,(eq 5 (by decide)).trans ptr5⟩
  · unfold Tagged;rw [l,n,p];exact tagged
  · obtain ⟨_,pre,_⟩ := rows.frame
    exact unpin_chart (packet_chart acc bk order blank result part
      (fun i m => by rw [pre.eq];exact Finmap.mem_union.mpr (.inr m)))
  · intro y my z mz
    obtain ⟨_,my',rfl⟩ := List.mem_map.mp my
    obtain ⟨_,mz',rfl⟩ := List.mem_map.mp mz
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp my'
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mz'
    exact packet_separate (v:=i) (w:=j) acc mi mj
  · rw [l,n,←part.eq]
    exact result.ends (s:=s) (t:=t) ends keys keep
  intro v mv
  obtain ⟨_,mv',rfl⟩ := List.mem_map.mp mv
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv'
  obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
  obtain ⟨_,lk,left,right⟩ := patch_rim rows acc q mq
  obtain ⟨_,rd,eq⟩ := book_keep bk lk
  obtain ⟨_,src,dst⟩ := result.locs _ mu
  cases Option.some.inj (src.symm.trans rd)
  exact ⟨rfl,patch_origin rows pts cache acc q mq,_,unframe part dst (acc.locOut q mq),
    (eq 8 (by decide)).trans left,(eq 9 (by decide)).trans right⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
