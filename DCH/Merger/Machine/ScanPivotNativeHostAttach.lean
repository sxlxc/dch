module

public import DCH.Merger.Machine.ScanPivotNativeHostSeek
import Mathlib.Tactic

/-! One finite attach routine performs both forward and reverse association on all inserted handles, with no control supplied proportional to the packet. -/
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

def attach (d : Bool) : Routine 10 9 := .seq 0 ((opening d).code 0) serial

def Ready (s : Local) (d : Bool) (f : File) (arc : List Point) : Prop :=
  ∃i j stop endB,Before s d i j ∧
    FingerTree.Code.read s.heap j (SharedHandle.side d)=some (.ptr stop) ∧
    FingerTree.Code.read s.heap stop 1=some (nextAt (arc.map f.coded) endB) ∧
    FingerTree.Code.read s.heap i 1=some (nextAt (arc.map f.local_) (s.reg 8)) ∧
    Tape s.heap f arc (s.reg 8) endB

theorem attach_runs (zero : s.reg 0=.nil) (input : Ready s d f arc) :
    ∃t,(attach d).Runs s t (16*arc.length+20) s.size ∧
      Tied s.heap t.heap f arc ∧ fixed s t := by
  obtain ⟨i,j,stop,endB,pre,shell,one,two,tape⟩ := input
  obtain ⟨a,exec,eq,here,there,regs⟩ := opening_exec zero pre shell one two
  have open_ := ((opening d).sound 0 exec).1
  obtain ⟨t,rest,tied,frame⟩ := serial_runs (s:=a) (f:=f) (arc:=arc) (endB:=endB)
    (endA:=s.reg 8) (eq ▸ tape) here there (regs _ (by decide))
  have sz : a.size=s.size := congrArg Finset.card (congrArg Finmap.keys eq)
  have cost : (opening d).cost≤18 := by cases d <;> decide
  rw [eq] at tied
  exact ⟨t,(Routine.seq_runs 0 open_ rest).mono (by omega) (by simp [sz]),tied,
    fun j hj => (frame j hj).trans (regs j hj)⟩

def Protected (f : File) (arc : List Point) (dir l r : ℕ) (A B : List Cell)
    (loc : Point → ℕ) : Prop :=
  ∀x∈arc,f.base x∉[dir,l,r] ∧ f.base x∉(A++B).map Cell.addr ∧
    f.base x∉(A++B).map (loc ∘ Cell.point)

theorem Tied.source (e : Tied h k f arc) (guard : Protected f arc dir l r A B loc) :
    SourceFrame h k dir l r A B loc := by
  have eq (i) (u : Fin 9) (hu : u≠7) (out : i∉arc.map f.base) (w)
      (rd : FingerTree.Code.read h i u=some w) : FingerTree.Code.read k i u=some w :=
    (e.frame i u (.inr out) (.inl hu)).trans rd
  constructor
  · intro i hi u hu
    apply eq _ _ (by fin_cases u <;> first | decide | simp at hu)
    intro hit;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    exact (guard _ hq).1 hi
  · intro c hc u hu
    apply eq _ _ (by fin_cases u <;> first | decide | simp at hu)
    intro hit;obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
    exact (guard _ hq).2.1 (id ▸ List.mem_map_of_mem hc)
  · intro c _ u hu w rd
    exact (e.frame c.base u (.inl (by fin_cases u <;> first | decide | simp at hu))
      (.inl (by fin_cases u <;> first | decide | simp at hu))).trans rd
  intro q hq u hu
  apply eq _ _ (by fin_cases u <;> first | decide | simp at hu)
  intro hit;obtain ⟨x,hx,id⟩ := List.mem_map.mp hit
  apply (guard _ hx).2.2
  rw [←List.map_map,id]
  exact List.mem_map_of_mem hq

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
