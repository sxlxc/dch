module

public import DCH.Merger.Machine.ScanPivotNativeHostHinge
import Mathlib.Tactic

/-! The only program parameter is the physical coded certificate update. The outer trace uses its actual final heap and ignores all report registers. Both time and peak compose on that same execution. -/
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

def charge (K : ℕ) := K*Specialized.rate+224

def ticks (K : ℕ) (out : CallResult (Labelled.Manager c.inner)) (n : ℕ) :=
  K*out.time+53*n+86*out.output.length+224

def height (K : ℕ) (s : Local) (out : CallResult (Labelled.Manager c.inner)) (n : ℕ) :=
  s.size+K*out.peak+2*n+out.output.length

theorem cost (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (legal : LegalReplace I d p L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out) (K : ℕ) (s : Local) :
    ticks (c:=c) K out L.length+K*out.state.phi≤K*v₀.phi+charge K*(1+L.length+(fresh_).length) ∧
    height (c:=c) K s out L.length≤s.size+charge K*(1+I.left.length+I.right.length+L.length) := by
  have answer := Specialized.replace_correct fits fit ok state.rep legal run
  have count : out.output.length=(fresh_).length := by rw [answer.ordered,List.length_map]
  have a := Nat.mul_le_mul_left K answer.work
  have b := Nat.mul_le_mul_left K answer.peak
  have c := RimDelete.count_delta ok legal
  have d := RimDelete.visible_count target_
  have e : (fresh_).length≤(target_).visible.length := List.length_filter_le ..
  unfold RimDelete.count at c d
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,count] at a
  rw [←Nat.mul_assoc] at b
  simp only [height,ticks,charge,Nat.add_mul,count]
  constructor <;> omega

theorem compose (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (initial : Housing c v₀ ρ D dir l r A B I start s.heap)
    (ne : dir≠headers l r d) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (ready : route.exec s=some m₀) (at_ : At s m₀ start p (link_ p) dir L)
    (run : raw_ raw)
    (core : P₀.Runs m₀ t (K*raw.time) (s.size+K*raw.peak))
    (returned : CoreReturn c v₀ raw.state ρ D s t dir l r A B I start p L) :
    ∃a out es loc,(operation P₀ d).Runs s a (ticks (c:=c) K out L.length) (height (c:=c) K s out L.length) ∧
      (Specialized.ops c).replace v₀ d (name p) L out ∧ out.state.core.raw=raw.state ∧
      Tagged c out.state target_ freshName_ ∧
      Result c out.state ρ D t a dir l r A B es I target_ d L start loc := by
  have ok := initial.1.1.index.choose_spec.legal
  obtain ⟨out,call,eq,ctime,cpeak⟩ := direct state fits fit ok dis legal gone run
  rw [←eq] at returned
  obtain ⟨es,reg,index,align_,stored,stage⟩ := open_core state fits fit dis legal gone call initial returned
  obtain ⟨a,loc,body,tags,res⟩ := edit_runs (s:=t) state fits fit dis now legal gone call index rfl align_
    stored stage returned.arg returned.root returned.packet ne private_
  have first := Routine.seq_runs 0 core body
  have test := at_.test
  rw [decide_eq_false gone] at test
  have branch := Routine.branch_runs (P:=((assign (.clear 0)).code 0)) (Q:=restore d P₀) test first
  have result := Routine.seq_runs 0 (route.sound 0 ready).1 branch
  have charge := Nat.mul_le_mul_left K ctime
  have room := Nat.mul_le_mul_left K cpeak
  have upper := core.output_size
  have sky : m₀.size=s.size := by simp [PointerMachine.Store.size,at_.heap]
  have count : out.output.length=(fresh_).length := by
    rw [(Specialized.replace_correct fits fit ok state.rep legal call).ordered,List.length_map]
  have step : route.cost≤16 := by decide
  exact ⟨a,out,es,loc,result.mono (by unfold ticks;omega) (by unfold height;omega),call,eq,tags,res⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
