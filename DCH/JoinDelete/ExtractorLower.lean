module

public import DCH.JoinDelete.ExtractorDisplay
public import DCH.JoinDelete.ExtractorDecrement
import Mathlib.Tactic

/-! Recover the leaf descent with the parent ready to publish. The caller representation is supplied on the heap before the splice. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

variable {owner : ℕ} {z : Storage} {outer : List Cell}

structure Background (D : Physical.Directory) (live : Point → Bool) (root owner : ℕ)
    (pre post : List Cell) (pivot : Cell) (T : Finset Point)
    (h : Storage) (dir : ℕ) (I : Inputs) : Prop where
  data : ∃z out,Display D live root pre post pivot I.right.toFinset T z ∧ Thread h owner out ∧
    Extends z h ∧ ∀i∈z.keys,i∉owner::out.map Cell.addr ∧ External h dir I i

theorem Placed.level_child (init : Placed D (pre++pivot::post) owner h dir s I loc)
    (display : Background D live root owner pre post pivot T h dir I) (time units cap : ℕ)
    (initialCount : FingerTree.Code.read h owner 2=some (.scalar I.right.toFinset.card)) :
    ∃j, Link D h loc.locate pivot j ∧ FingerTree.Code.read h j 2=some (.ptr owner) ∧
      Descent countedLeaf (CheckedRun.atForm publicOps live .leaf) D live
        (Level D live root owner h pre post pivot I.right.toFinset T) cap h
        ⟨.leaf I.right,time,units⟩ pivot.point owner j pivot.addr dir s I loc := by
  obtain ⟨z,out',data,old,more,sep⟩ := display.data
  have parentChain := (data.thread.extend more).cells
  have here : pivot∈pre++pivot::post := by simp
  have mem : pivot.point∈I.visible := init.points ▸ List.mem_map_of_mem here
  obtain ⟨reg,l,r,A,B,es,out,eq,ready,stored,thread,pts,bases,fields,away⟩ := init.rows
  have exact_ := thread_determined old thread
  subst out'
  obtain ⟨v,hv,same⟩ := List.mem_map.mp (show pivot.point∈out.map Cell.point by rw [pts,←init.right];exact mem)
  obtain ⟨x,hx,pt,bottom,own,below⟩ := fields v hv
  obtain ⟨j,link⟩ := init.slots pivot here
  obtain ⟨k,lx⟩ := init.slots x hx
  have atx := lx.index
  rw [pt,same] at atx
  have equal := Word.ptr.inj (Option.some.inj (atx.symm.trans link.index))
  subst k
  have leaf_eq := Word.ptr.inj (Option.some.inj (below.symm.trans lx.leaf))
  subst j
  refine ⟨v.addr,link,own,?_⟩
  have member := points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp mem))
  obtain ⟨e,he,_,addr⟩ := ready.item member
  have en : loc.locate pivot.point=e.addr := by rw [eq,←addr]
  have handle : FingerTree.Code.read h pivot.addr 3=some (.ptr (loc.locate v.point)) := by rw [same];exact link.handle
  have parent : FingerTree.Code.read h (loc.locate v.point) 8=some (.ptr dir) := by
    rw [same,en];exact (ready.refs e he).2.2.1
  have notIn : loc.locate v.point∉owner::out.map Cell.addr := by
    rw [same,en];exact (away _ (List.mem_append_right _ (List.mem_map_of_mem he))).1
  have index : FingerTree.Code.read h v.base 6=some (.ptr v.addr) := by
    rw [bases _ hv,same];exact link.index
  have canonical : out.map Cell.point=UpperChain (out.map Cell.point).toFinset := by rw [pts];exact ready.legal.2

  have positive : 0<I.right.toFinset.card := Finset.card_pos.mpr
    ⟨v.point,List.mem_toFinset.mpr (pts ▸ List.mem_map_of_mem hv)⟩
  have entered : FingerTree.Code.read h owner 2=some (.scalar (I.right.toFinset.card-1+1 : ℕ)) := by
    rwa [Nat.sub_add_cancel positive]
  have frame (k) (counted : FingerTree.Code.read k owner 2=some (.scalar (I.right.toFinset.card-1 : ℕ))) (keep : ∀i∉owner::out.map Cell.addr,∀f,FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
      Level D live root owner h pre post pivot I.right.toFinset T (unwound k pivot.addr v.addr) dir s I loc := by
    have original : Stored D dir l r A B I (locate es) h := by rw [←eq];exact stored
    obtain ⟨cache,postReady⟩ := after_splice ready original thread (fun i hi => (away _ hi).1)
      (fun hi => (away _ hi).2 (List.mem_map_of_mem here)) (Chain.hasPayload parentChain here) hv keep
    rw [←eq] at cache
    have rootFree := (sep root (Finmap.mem_of_lookup_eq_some (fetch data.count).choose_spec.1)).1
    have vfree : v.addr∈out.map Cell.addr := List.mem_map_of_mem hv
    have ne : owner≠v.addr := fun e => (List.nodup_cons.mp thread.unique).1 (e.symm ▸ vfree)
    have retain (i) (diff : i≠v.addr) (f) (other : f≠5) :
        FingerTree.Code.read (unwound k pivot.addr v.addr) i f=FingerTree.Code.read k i f := by
      simp only [unwound,FingerTree.Code.read,Finmap.lookup_erase_ne diff]
      exact SharedHandle.read_set_other _ _ _ _ _ _ (.inr other)
    have saved (f) (diff : f≠5) := (retain root
      (fun e => rootFree (.tail _ (e.symm ▸ vfree))) f diff).trans (keep root rootFree f)
    have measured : Measured h (unwound k pivot.addr v.addr) root owner I.right.toFinset T dir I := by
      refine ⟨(retain owner ne 2 (by decide)).trans counted,fun e => rootFree (List.mem_cons.mpr (.inl e.symm)),
        external_of_ready postReady (fun hit => (away _ hit).1 List.mem_cons_self),?_⟩
      intro i head_
      have off : i∉owner::out.map Cell.addr := by
        intro hit
        rcases List.mem_cons.mp hit with e|mem
        · exact head_.distinct e
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
        obtain ⟨_,_,_,_,at_,_⟩ := fields x hx
        have bad := head_.count.symm.trans at_
        cases bad
      have diff : i≠v.addr := fun e => off (.tail _ (e.symm ▸ vfree))
      exact ⟨(saved 3 (by decide)).trans head_.left,(saved 4 (by decide)).trans head_.right,
        (retain i diff 2 (by decide)).trans ((keep i off 2).trans head_.count),
        external_of_ready postReady (head_.external _ _ _ _ _ _ ready),head_.different,head_.distinct⟩
    refine ⟨measured,⟨init.paired.1,l,r,A,B,cache,?_⟩,_,
      retained_display data more (fun i hi => (sep _ hi).1) hv keep,?_,data.detached,data.off_root⟩
    · intro q hq no
      exact False.elim (no (ready.legal.2 ▸ List.mem_toFinset.mp hq))
    · intro i hi
      rw [set_keys] at hi
      exact external_of_ready postReady ((sep _ hi).2 _ _ _ _ _ _ ready)
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hv
  have call := counted_descent live D (Level D live root owner h pre post pivot I.right.toFinset T)
    cap h before after v time units owner pivot.addr dir s I loc thread canonical (bases _ hv)
    index bottom link.parent handle parent notIn entered frame
  rw [pts,same] at call
  exact call

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
