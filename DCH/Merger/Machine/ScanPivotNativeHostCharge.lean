module

public import DCH.Merger.Machine.ScanPivotNativeHostCompose
import Mathlib.Tactic

/-! A compositional PM theorem for both input sides. Only the raw strike requires an implementation. In particular no certificate update or special return heap is assumed for retained pivots. -/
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

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

theorem no_alias (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (shown : p∈I.visible)
    (prior : Housing c v₀ ρ D dir l r A B I start s.heap) (d : Bool) :
    dir≠headers l r d := by
  obtain ⟨_,_,ready,_⟩ := prior.1.1.expose
  have rows : Thread s.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact ready.roots.leftSource | exact ready.roots.rightSource
  have present : ref_ before_∈(heap_).keys := by
    obtain ⟨g,hg⟩ := Retained.visible_owned _ (rim fits shown).1
    obtain ⟨_,_,st,_⟩ := state
    have own := Labelled.marked (Tie.key_mem ∅ (Tie.side_in hg)) c.code
    have hit : c.code.top src_ ∅ before_∈(pad_).points := by
      rw [st.ready.1]
      exact Tie.side_in (Bordered.padded c.inner own)
    obtain ⟨_,tab⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
    obtain ⟨e,he,_,id⟩ := tab.item (points_of_ready tab hit)
    change e.addr=ref_ before_ at id
    rw [←id]
    exact Retained.read_live (tab.refs e he).2.2.1
  intro eq
  have link := prior.2.1.bounds.1
  rw [eq,rows.forward.1] at link
  cases shape : cells d A B with
  | nil => rw [shape] at link;simp [nextAt] at link
  | cons x xs =>
    rw [shape] at link
    have id : x.addr=ρ (ref_ before_) := Word.ptr.inj (Option.some.inj link)
    exact (prior.2.1.apart _ present).2.1 (id ▸
      List.mem_map_of_mem (Retained.side_in (d:=d) (show x∈cells d A B by rw [shape];exact List.mem_cons_self)))

def Strike (P₀ : Routine 10 9) (K : ℕ) (c : Specialized.Setting)
    (v₀ : Labelled.Manager c.inner) (ρ : ℕ → ℕ) (D : Physical.Directory) (s : Local)
    (dir l r : ℕ) (A B : List Cell) (I : Inputs) (start : Point → ℕ) (d : Bool) (p : Point)
    (L : List Point) : Prop :=
  ∀u,At s u start p (ρ (address c v₀ I p)) dir L → p∉L →
    ∃raw t,(Bordered.ops c.inner).replace v₀.core.raw d (address c v₀ I p)
      (L.map (c.code.cell ∅ d)) raw ∧
      P₀.Runs u t (K*raw.time) (s.size+K*raw.peak) ∧
      CoreReturn c v₀ raw.state ρ D s t dir l r A B I start p L

theorem operation_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (legal : LegalReplace I d p L)
    (initial : Housing c v₀ ρ D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (strike : Strike P₀ K c v₀ ρ D s dir l r A B I start d p L) :
    ∃a out loc work peak,
      (operation P₀ d).Runs s a work peak ∧
      (Specialized.ops c).replace v₀ d (name p) L out ∧
      Tagged c out.state target_ freshName_ ∧
      (∃t es,Result c out.state ρ D t a dir l r A B es I target_ d L start loc) ∧
      work+K*out.state.phi≤K*v₀.phi+charge K*(1+L.length+(fresh_).length) ∧
      peak≤s.size+charge K*(1+I.left.length+I.right.length+L.length) := by
  have ok := initial.1.1.index.choose_spec.legal
  by_cases keep : p∈L
  · obtain ⟨a,out,exec,call,tags,result⟩ := idle_runs (es:=[]) state fits legal keep initial arg root packet P₀
    obtain ⟨paid,space⟩ := cost state fits fit ok legal call K s
    exact ⟨a,out,start,_,_,exec,call,tags,⟨s,[],result⟩,
      le_trans (Nat.add_le_add (show 18≤ticks (c:=c) K out L.length by unfold ticks;omega) le_rfl) paid,
      le_trans (show s.size≤height (c:=c) K s out L.length by unfold height;omega) space⟩
  obtain ⟨u,exec,at_⟩ := route_exec initial legal arg root packet
  obtain ⟨raw,t,run,core,post⟩ := strike u at_ keep
  obtain ⟨a,out,es,loc,go,call,_,tags,result⟩ := compose state fits fit dis now legal keep initial
    (no_alias state fits legal.exposed initial d) private_ exec at_ run core post
  exact ⟨a,out,loc,_,_,go,call,tags,⟨t,es,result⟩,cost state fits fit ok legal call K s⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
