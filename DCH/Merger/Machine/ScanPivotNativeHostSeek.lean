module

public import DCH.Merger.Machine.ScanPivotNativeHostSerial
import Mathlib.Tactic

/-! A guarded predecessor access starts both streams, including either empty-prefix case. No merger report or packet handle is passed in a register. -/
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

def opening (d : Bool) : Small :=
  .seq (.branch (.equal 7 0)
    (.seq (load 9 (SharedHandle.side d) 7)
      (.seq (load 9 1 6) (if d then load 6 1 6 else .skip)))
    (.seq (load 7 2 6) (load 6 7 6)))
    (.seq (load 6 (SharedHandle.side d) 6) (.seq (load 6 1 6) (load 7 1 7)))

inductive Before (s : Local) (d : Bool) : ℕ → ℕ → Prop where
  | border {dir i j k : ℕ}
      (none_ : s.reg 7=.nil) (root : s.reg 9=.ptr dir)
      (header : FingerTree.Code.read s.heap dir (SharedHandle.side d)=some (.ptr i))
      (sentinel : FingerTree.Code.read s.heap dir 1=some (.ptr j))
      (next : if d then FingerTree.Code.read s.heap j 1=some (.ptr k) else j=k) :
      Before s d i k
  | inner {i j k : ℕ}
      (at_ : s.reg 7=.ptr i)
      (user : FingerTree.Code.read s.heap i 2=some (.ptr j))
      (back : FingerTree.Code.read s.heap j 7=some (.ptr k)) : Before s d i k

theorem opening_exec {j₀ : ℕ} (zero : s.reg 0=.nil) (from_ : Before s d i j₀)
    (shell : FingerTree.Code.read s.heap j₀ (SharedHandle.side d)=some (.ptr stop))
    (next : FingerTree.Code.read s.heap stop 1=some endB)
    (fresh : FingerTree.Code.read s.heap i 1=some endA) :
    ∃t,(opening d).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 7=endA ∧ t.reg 6=endB ∧ fixed s t := by
  let begin : Small := .branch (.equal 7 0)
    (.seq (load 9 (SharedHandle.side d) 7)
      (.seq (load 9 1 6) (if d then load 6 1 6 else .skip)))
    (.seq (load 7 2 6) (load 6 7 6))
  obtain ⟨a,act,eq,one,two,keep⟩ : ∃a,begin.exec s=some a ∧ a.heap=s.heap ∧
      a.reg 7=.ptr i ∧ a.reg 6=.ptr j₀ ∧ fixed s a := by
    cases from_ with
    | @border dir i j k none_ root header sentinel hop =>
      let x := s.put 7 (.ptr i)
      let y := x.put 6 (.ptr j)
      have test : (Comparison.equal 7 0).target s=some true := by simp [Comparison.target,none_,zero]
      have first : (load 9 (SharedHandle.side d) 7).exec s=some x := load_exec root header
      have second : (load 9 1 6).exec x=some y := load_exec (s:=x) root sentinel
      simp only [begin,Script.exec,test,first,second,Option.bind_some,↓reduceIte]
      cases d with
      | false =>
        have e : j=j₀ := hop
        refine ⟨y,rfl,rfl,rfl,congrArg Word.ptr e,?_⟩
        intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl
      | true =>
        refine ⟨y.put 6 (.ptr j₀),load_exec (s:=y) (i:=j) rfl hop,rfl,rfl,rfl,?_⟩
        intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl
    | @inner i j k at_ user back =>
      let x := s.put 6 (.ptr j)
      have test : (Comparison.equal 7 0).target s=some false := by simp [Comparison.target,at_,zero]
      have first : (load 7 2 6).exec s=some x := load_exec at_ user
      have second : (load 6 7 6).exec x=some (x.put 6 (.ptr j₀)) := load_exec (s:=x) (i:=j) rfl back
      refine ⟨x.put 6 (.ptr j₀),by simp only [begin,Script.exec,test,first,second,Option.bind_some,Bool.false_eq_true,↓reduceIte],
        rfl,at_,rfl,?_⟩
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl
  let b := a.put 6 (.ptr stop)
  let e := b.put 6 endB
  have first : (load 6 (SharedHandle.side d) 6).exec a=some b :=
    load_exec two (by rw [eq];exact shell)
  have second : (load 6 1 6).exec b=some e :=
    load_exec (s:=b) (i:=stop) rfl (show FingerTree.Code.read a.heap stop 1=_ by rw [eq];exact next)
  have third : (load 7 1 7).exec e=some (e.put 7 endA) :=
    load_exec (s:=e) one (show FingerTree.Code.read a.heap i 1=_ by rw [eq];exact fresh)
  refine ⟨e.put 7 endA,?_,eq,rfl,rfl,?_⟩
  · change (Script.seq begin _).exec s=_
    simp only [Script.exec,act,first,second,third,Option.bind_some]
  intro r hr
  rw [←keep r hr]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
