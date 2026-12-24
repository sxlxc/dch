module

public import DCH.Merger.Machine.ScanPivotNativeHostRaw
import Mathlib.Tactic

/-! The physical route instruction supplies the raw certificate handle and tests the pivot-retention branch by comparing the two caller-base pointers. -/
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

def route : Small := .seq Init.compareHead (load 0 7 2)

structure At (s t : Local) (loc : Point → ℕ) (p : Point) (id dir : ℕ) (L : List Point) : Prop where
  heap : t.heap=s.heap
  addr : t.reg 0=.ptr (loc p)
  coded : t.reg 2=.ptr id
  input : t.reg 1=s.reg 1
  home : t.reg 9=.ptr dir
  test : (Comparison.equal 6 7).target t=some (decide (p∈L))

theorem route_exec (prior : Housing c v₀ ρ D dir l r A B I start s.heap)
    (legal : LegalReplace I d p L) (arg : s.reg 0=.ptr (start p))
    (root : s.reg 9=.ptr dir) (packet : Packet D s.heap L (s.reg 1)) :
    ∃t,route.exec s=some t ∧ At s t start p (link_ p) dir L := by
  obtain ⟨u,go,heap,addr,values,home,test⟩ := Init.compareHead_exec prior.1 arg packet legal
  let t := u.put 2 (.ptr (link_ p))
  have load_ : (load 0 7 2).exec u=some t :=
    load_exec (addr.trans arg) (by rw [heap];exact prior.2.1.back _ (Tie.visible_point legal.exposed))
  refine ⟨t,by simp only [route,Script.exec,go,Option.bind_some,load_],heap,addr.trans arg,rfl,values,
    home.trans root,?_⟩
  exact test

def restore (d : Bool) (raw : Routine 10 9) : Routine 10 9 := .seq 0 raw (edit d)
def operation (raw : Routine 10 9) (d : Bool) : Routine 10 9 :=
  .seq 0 (route.code 0) (.branch (.equal 6 7) ((assign (.clear 0)).code 0) (restore d raw))

theorem idle_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (legal : LegalReplace I d p L) (keep : p∈L)
    (prior : Housing c v₀ ρ D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (P : Routine 10 9) :
    ∃t out,(operation P d).Runs s t 18 s.size ∧
      (Specialized.ops c).replace v₀ d (name p) L out ∧
      Tagged c out.state target_ freshName_ ∧
      Result c out.state ρ D s t dir l r A B es I target_ d L start start := by
  obtain ⟨u,go,e⟩ := route_exec prior legal arg root packet
  have ok := prior.1.1.index.choose_spec.legal
  have eq : target_=I := by rw [Solo.retain_one ok legal keep,Retained.unchanged]
  have read := entry state fits ok legal (by rw [eq];exact fits)
  rw [decide_eq_true keep] at read
  have run : (Specialized.ops c).replace v₀ d (name p) L (Labelled.keep v₀ (name p) L) :=
    Labelled.Replace.same read
  have test := e.test
  rw [decide_eq_true keep] at test
  have tiny : ((assign (.clear 0)).code 0).Runs u (u.put 0 .nil) 1 u.size :=
    ((assign (.clear 0)).sound 0 (s:=u) (t:=u.put 0 .nil) rfl).1
  have act := Routine.seq_runs 0 (route.sound 0 go).1
    (Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=restore d P) test tiny)
  obtain ⟨tags,result⟩ := idle (es:=es) (s:=u) state fits legal keep run (by rw [e.heap];exact prior)
  have sz : u.size=s.size := by simp [PointerMachine.Store.size,e.heap]
  exact ⟨_,_,act.mono (by decide) (by omega),run,tags,preserves e.heap result⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
