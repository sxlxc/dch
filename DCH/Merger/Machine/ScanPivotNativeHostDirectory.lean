module

public import DCH.Merger.Machine.ScanPivotNativeHostStable
import Mathlib.Tactic

/-! The compact splice uses directory fields five and six as scratch. The two coded sentinels in fields one and seven stay live and unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

theorem kept_bounds {u v : Memory} (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w)
    (ne : dir≠headers l r d)
    (bounds : Bounds a.heap dir head_ stop) :
    Bounds w.heap dir head_ stop := by
  have src := st.model.input.ready
  have skip := outside_packet (data:=st.model.input) (Retained.read_live bounds.1)
  have apart : dir∉(pre++old::post).map Cell.addr := by
    rw [←st.model.split]
    intro hi
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hi
    exact src.reserved (List.mem_cons_self (a:=dir)) (List.mem_append_left _
      (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in hq)))
  have out : dir∉localAddrs (headers l r d) pre post xs := by
    simp only [localAddrs,List.map_append,List.mem_cons,List.mem_append]
    rintro (eq|((left|right)|fresh))
    · exact ne eq
    · exact apart (by simp [left])
    · exact apart (by simp [right])
    · exact skip fresh
  obtain ⟨sh,_,handle⟩ := st.header_away (i:=dir) (by simp)
  have saved (f : Fin 9) (hf : f≠5 ∧ f≠6) (u : Word) (rd : FingerTree.Code.read a.heap dir f=some u) :
      FingerTree.Code.read w.heap dir f=some u := by
    have eq : FingerTree.Code.read w.heap dir f=FingerTree.Code.read v.heap dir f := by
      simp only [ret.erased,kept,FingerTree.Code.read,Finmap.lookup_erase_ne sh,Finmap.lookup_erase_ne handle]
    rw [eq,st.splice.field _ _ (.inl out) (.inl skip) (.inl ne)]
    exact st.reg.header (by simp) hf rd
  exact ⟨saved _ (by decide) _ bounds.1,saved _ (by decide) _ bounds.2⟩

theorem call_dir (ready : SharedHandle.Creation.Ready a I dir l r A B es) (same : s.heap=a.heap)
    (arg : s.reg 0=.ptr (locate es p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d))
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset)
    (bases : BasesFrom D A B) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (ne : dir≠headers l r d) (bounds : Bounds a.heap dir head_ stop) :
    ∃ w pre old post xs loc,(Borrowed.program d).Runs s ⟨w.regs,w.heap⟩ (37*L.length+76) (s.size+2*L.length) ∧
      w.heap.keys.card+2=a.heap.keys.card+2*L.length ∧
      Bounds w.heap dir head_ stop ∧ Updated D d a w I dir l r A B es p L pre old post xs loc := by
  obtain ⟨t,xs,copy,data,base,blank,size⟩ := receive ready same arg root packet d
  have privacy (c) (hc : c∈xs) : c.base∉[dir,l,r] := by
    rw [base c hc]
    exact private_ _ (data.source ▸ List.mem_map_of_mem (f:=Cell.point) hc)
  obtain ⟨w,n,u,v,ids,old,pre,post,run,st,rfl,ret,count,staged⟩ :=
    Borrowed.patch data legal gone away dis blank privacy
  obtain rfl := data.source.symm
  obtain ⟨srcL,srcR⟩ := ret.neighbors st
  obtain ⟨pubL,pubR⟩ := ret.public st
  refine ⟨w,pre,old,post,xs,st.model.loc,(Routine.seq_runs 0 copy run).mono (by omega) ?_,
    ?_,kept_bounds st ret ne bounds,st.model.split,rfl,rfl,staged,?_,fun _ h => st.model.loc_old h,?_,data.fresh,
    ret.handle_,ret.zero,srcL,srcR,pubL,pubR,fun q h ne => ret.handles st dis (q:=q) (by
      rw [List.map_append,staged.left,staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp h).imp List.mem_toFinset.mp List.mem_toFinset.mp)) ne,
    fun _ live => ret.frame st live⟩
  · change max (s.size+_) (t.size+_)≤_
    omega
  · change w.heap.keys.card+2=t.size+xs.length at count
    rw [count,size,Store.size,same,List.length_map]
    omega
  · intro c hc
    rcases st.model.new_or_old hc with h|h
    · exact base _ h
    · exact bases _ h
  · intro c hc
    rw [st.model.loc_new hc]
    exact fun h => st.model.run.fresh c hc (unshared st dis _ hc)
      (Finmap.mem_keys.mpr (Finmap.lookup_isSome.mp (by
        obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp h))
        exact Option.isSome_iff_exists.mpr ⟨row,st.model.input.ext _ _ lk⟩)))

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
