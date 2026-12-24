module
public import DCH.Unified.Merger.SpineFront.PacketChart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath CutList
open TaggedLane SymbolicApply
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {xs : List Point} {s t : Store R_win 10} {x : Data}
  {h f : Heap} {lo hi : Loc} {a : Anchors} {u : IncidentRec} {old : InitLane.Wide}

structure MarkedPacket (D : Directory) (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (s t : Store R_win 10) (f : Heap) : Prop where
  keys : t.heap.keys = s.heap.keys
  keep : ∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)
  result : ∃ k, ∃ vs : List Loc, ∃ e, let marked := vs.map (assigned x lo a.pivot hi)
    Split t.heap k f ∧ k.keys.card = 4 * xs.length ∧
    Committed s.heap t.heap (winnerWord x lo a.pivot hi) vs ∧
    PacketBases D marked ∧ marked.map Loc.point = packet false a.pivot.side xs ∧
    PacketFields k a.pivot.side marked ∧ Tagged k marked (fun _ _ => none) ∧ Assets k marked ∧
    PacketChart k marked ∧
    (∀ v ∈ marked, ∀ w ∈ marked, v.node ≠ w.addr) ∧
    Ends (mainBank t) k (marked.map Loc.addr) (marked.map Loc.node) e ∧
    (mainBank t).reg 8 = .nil ∧
    t.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi (CutList.payload marked) then 1 else 0)

theorem markBuilt_runs (made : Built D xs a.pivot.side f (mainBank s))
    (left : CandStored s.heap (s.reg (win 45)) (choiceOf x lo))
    (mid : CandStored s.heap (s.reg (win 46)) (choiceOf x a.pivot))
    (right : CandStored s.heap (s.reg (win 47)) (choiceOf x hi)) :
    ∃ t, markLocators.Runs s t (35 + xs.length * (112 + 3 * predClock polyOrient)) s.size ∧
      MarkedPacket D x a lo hi xs s t f := by
  obtain ⟨v,rows,res,idx⟩ := made
  obtain ⟨k,sp,sz,sub⟩ := idx.basic.frame rows
  obtain ⟨vs,ads,ys,pts,cache,bases,acc,bk,order,blank⟩ := idx.rows
  obtain ⟨e,ends⟩ := acc.ends (t:=mainBank s) bk order res.head sub
  obtain ⟨la,na,pa⟩ := packed_maps acc.len
  rw [← na,← la] at ends
  let us := packed vs ads
  have tag := packet_tagged acc bk order sp
  have assets := packet_assets rows acc bk order sp
  have nd := pair_unique tag.nd (by rw [la];exact acc.locators) (fun _ m _ n => packet_separate acc m n)
  have top : s.reg (win 34) = after us := by
    have eq : after us = front (us.map Loc.node) := by cases us <;> rfl
    rw [eq,show us.map Loc.node = ads from na]
    exact res.head.trans acc.start
  have path : Tagged s.heap us (fun _ _ => none) := tag.embed sp
  obtain ⟨t,run,done_,_,keep,bit⟩ := markLocators_runs path nd
    (fun _ m => Finmap.mem_of_lookup_eq_some (sp.read (Finmap.mem_iff.mp (assets.loc m)).choose_spec)) top left mid right
  have result : Committed s.heap t.heap (winnerWord x lo a.pivot hi) us := done_
  obtain ⟨w,part,keys,frame⟩ := result.frame sp (fun _ m => assets.loc m)
  have tagged := tag.move frame.nodes
  have len : us.length = xs.length := by simpa [packet] using congrArg List.length (pa.trans pts)
  rw [len] at run
  let marked := us.map (assigned x lo a.pivot hi)
  have n : marked.map Loc.node = us.map Loc.node := by unfold marked;rw [List.map_map];rfl
  have l : marked.map Loc.addr = us.map Loc.addr := by unfold marked;rw [List.map_map];rfl
  have p : marked.map Loc.point = us.map Loc.point := assigned_points
  have eq : CutList.payload marked = CutList.payload us := by simp only [CutList.payload,marked,List.map_map];rfl
  refine ⟨t,run,result.keys,keep,w,us,e,part,by rw [keys];exact sz,result,?_,p.trans (pa.trans pts),?_,?_,
    frame.assets assets,?_,?_,?_,(keep 8 (by decide)).trans res.index.nil,?_⟩
  · intro v mv i mi
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
    exact bases q mq i mi
  · refine ⟨by rw [l,la];exact acc.locators,?_,?_,?_,?_⟩
    · rw [l,la];exact packet_links acc bk result part
    rotate_left
    ·
      intro v mv
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
      obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
      obtain ⟨_,_,_,_,_,_,_,side,virt⟩ := cache q mq
      obtain ⟨lk,off,out⟩ := acc.caches q mq
      have read := book_same bk lk (fun z mz e => off (e.symm ▸ List.mem_map_of_mem
        (List.mem_reverse.mp (by rw [← order];exact List.mem_map_of_mem mz) : z.1 ∈ vs)))
      have keep := result.away q.cache (by rw [la];exact off)
      exact ⟨side,virt,unframe part (keep.trans read) out⟩
    · intro v mv
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
      obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
      obtain ⟨_,lk,_,_,_,blank₈,blank₉,_⟩ := cache q mq
      obtain ⟨_,rd,eq⟩ := book_keep bk lk
      obtain ⟨_,src,dst⟩ := result.locs _ mu
      cases Option.some.inj (src.symm.trans rd)
      exact ⟨_,unframe part dst (acc.locOut q mq),(eq 8 (by decide)).trans blank₈,
        (eq 9 (by decide)).trans blank₉⟩
    intro v mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    obtain ⟨_,node,ptr5⟩ := packed_node acc.paired mu
    obtain ⟨q,mq,_,_,rfl⟩ := packed_mem mu
    obtain ⟨_,lk,ptr,base,side,_⟩ := cache q mq
    cases Option.some.inj (node.symm.trans lk)
    obtain ⟨_,rd,eq⟩ := book_keep bk lk
    obtain ⟨_,src,dst⟩ := result.locs _ mu
    cases Option.some.inj (src.symm.trans rd)
    exact ⟨_,unframe part dst (acc.locOut q mq),(eq 2 (by decide)).trans ptr,
      (eq 0 (by decide)).trans base,(eq 4 (by decide)).trans side,(eq 5 (by decide)).trans ptr5⟩
  · change Tagged w marked _
    unfold Tagged;rw [l,n,p];exact tagged
  · obtain ⟨_,pre,_⟩ := rows.frame
    exact packet_chart acc bk order blank result part (fun i m => by rw [pre.eq];exact Finmap.mem_union.mpr (.inr m))
  · intro y my z mz
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp my
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mz
    exact packet_separate (v:=i) (w:=j) acc mi mj
  · change Ends _ w (marked.map Loc.addr) (marked.map Loc.node) e
    rw [l,n];exact result.ends ends keys keep
  change _ = Word.scalar (if flag x a lo hi (CutList.payload marked) then 1 else 0)
  rw [eq];exact bit


structure BuiltOwners (D : Directory) (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (s t : Store R_win 10) : Prop where
  packet : ∃ y, MarkedPacket D x a lo hi xs y t s.heap
  size : t.size = s.size + 4*xs.length
  keep : ∀ i : Fin 124, 16 ≤ i.val → i ≠ 34 → t.reg (win i) = s.reg (win i)

end DCH.Unified.Merger.SpineFront
