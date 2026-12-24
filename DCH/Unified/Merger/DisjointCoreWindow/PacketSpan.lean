module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open TaggedLane

/-- Retain the decomposition of the very same node chain used by the
machine, including the two guard registers. -/
structure PacketSpan (s : Store R_win 10) (J : Inputs) (G : Finset Point) (d flip : Bool)
    (lo hi : Loc) (xs : List Point) : Prop where
  left : s.reg (win 17) = .ptr lo.node
  right : s.reg (win 18) = .ptr hi.node
  west : s.reg (win 22) = .ptr lo.addr
  east : s.reg (win 23) = .ptr hi.addr
  path : ∃ pre vs post j,
    let lane := (pre ++ [lo]) ++ vs ++ hi :: post
    vs.map Loc.point = packet flip d xs ∧ lane.map Loc.point = source J G d ∧
    Tagged s.heap lane j

theorem CleanSplice.span
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v) :
    PacketSpan v J G b flip lo hi xs := by
  obtain ⟨z,s,y,w,saved,tab,st,made,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  have held (i : Fin 35) (l : 16 ≤ i.val) (r : i.val < 20) :=
    (joined.regs i (by omega) (by omega)).trans (made.ports.other i l (.inl r) (by omega))
  refine ⟨(held 17 (by decide) (by decide)).trans st.nodes.2.1,
    (held 18 (by decide) (by decide)).trans st.nodes.2.2,
    (joined.regs 22 (by decide) (by decide)).trans (made.ports.lo.trans ready.near.lo),
    (joined.regs 23 (by decide) (by decide)).trans (made.ports.hi.trans ready.near.hi),?_⟩
  obtain ⟨l,r,span,cur⟩ := out.plan.current
  have eq : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r := by simp [span]
  have nd := lane_nodup live.graph b
  rw [eq] at nd
  have left : a.pivot ∉ l ++ [lo] := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
  have right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  obtain ⟨chains,free,_⟩ := old_rows st
  cases flip
  · have sub : (l ++ [lo]) ++ hi :: r ⊆ remaining x a.pivot := by
      intro u m
      apply mem_remaining.mpr
      rw [List.mem_append] at m
      exact ⟨inAll (b:=b) (by rw [eq];simp at m ⊢;tauto),
        fun e => m.elim (fun n => left (e ▸ n)) (fun n => right (e ▸ n))⟩
    obtain ⟨k,ys,e,o,pts,frame⟩ := joining (remnant st)
      (b:=b) (D:=D) (xs:=xs) (s:=mainBank y) (t:=mainBank v) (f:=saved ∪ f)
      (a:=lo) (c:=hi) joined.result (sub (by simp)) (sub (by simp))
    have main := chains b
    rw [eq] at main free
    obtain ⟨j,chain⟩ := o.changed main free sub
    exact ⟨l,ys,r,j,pts,cur _ pts,chain.embed frame⟩
  obtain ⟨_,q,lk,sp,_⟩ := joined.result
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  obtain ⟨j,chain⟩ := demoted_tagged live.graph mp (fun _ m => inAll m) (chains b) lk
  rw [eq,List.map_append,List.map_cons,demoted_same left,demoted_same right,
    show demoted a.pivot a.pivot = lowerLoc a.pivot by simp [demoted]] at chain
  exact ⟨l,_,r,j,out.plan.lower rfl,cur _ (out.plan.lower rfl),by rw [List.append_assoc (l ++ [lo])];exact chain.embed sp⟩

theorem Queued.packetSpan
    (q : Queued x r b flip a lo hi v t f zs)
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v) :
    PacketSpan t J G b flip lo hi xs := by
  obtain ⟨left,right,west,east,pre,vs,post,j,pts,src,path⟩ := out.span
  exact ⟨(q.keep 17 (by decide)).trans left,(q.keep 18 (by decide)).trans right,
    (q.keep 22 (by decide)).trans west,(q.keep 23 (by decide)).trans east,
    pre,vs,post,j,pts,src,path.toLayout,fun i h => q.preserve (path.nodeRow i h)
      (.inl (by simp [TaggedBridgeSearch.taggedRow]))⟩


end DCH.Unified.Merger.DisjointCoreWindow
