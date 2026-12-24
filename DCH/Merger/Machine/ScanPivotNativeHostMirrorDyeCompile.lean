module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorDyeFormula
import Mathlib.Tactic

/-! A bounded straight-line program for the two finite-domain coordinates. Its 192-register bank leaves every caller pointer below register 64 intact. -/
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

namespace Mirror
open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

namespace Dye
open Perturb.Fixed
variable {δ : Tie.Dust} {a₀ a₁ : Mem}

def scalar (a : Form) (n : ℕ) := BridgeCode.assignments (a.ops reg tmp n)

theorem cost_assignments (ops_ : List (Assignment 192)) :
    (BridgeCode.assignments ops_).cost=2*ops_.length := by
  induction ops_ with
  | nil => rfl
  | cons a xs ih =>
    change 1+1+(BridgeCode.assignments xs).cost=_
    rw [ih,List.length_cons];omega

theorem cost_scalar (a : Form) (n : ℕ) : (scalar a n).cost=2*a.cells := by
  rw [scalar,cost_assignments,Expr.ops_length]

theorem run_scalar (a : Form) (n : ℕ) (sz : n+a.cells≤128)
    (arg : ∀b,entry.reg (reg b)=.scalar (values q b)) :
    ∃t,(scalar a n).exec entry=some t ∧ t.heap=entry.heap ∧
      t.reg (tmp n)=.scalar (a.eval (values q)) ∧ ∀i : Reg,i.val<64+n → t.reg i=entry.reg i := by
  obtain ⟨t,exec,value,kept⟩ := a.execute reg tmp n (values q) entry arg
    (fun b i _ hi eq => by
      have z := congrArg Fin.val eq
      change (reg b).val=64+i%128 at z
      cases b <;> norm_num [reg] at z <;> omega)
    (fun i j _ ai _ aj eq => by
      have z := congrArg Fin.val eq
      change 64+i%128=64+j%128 at z
      simpa [Nat.mod_eq_of_lt (ai.trans_le sz),Nat.mod_eq_of_lt (aj.trans_le sz)] using z)
  refine ⟨t,(assignments_exec ..).trans exec,assign_heap exec,value,?_⟩
  intro i low
  apply kept
  intro j lo hi eq
  have z := congrArg Fin.val eq
  change i.val=64+j%128 at z
  rw [Nat.mod_eq_of_lt (hi.trans_le sz)] at z
  omega

def script (δ : Tie.Dust) (d : Bool) : Code :=
  .seq (scalar (horiz δ d) 0) (scalar (vert δ d) 4)

theorem fee (δ : Tie.Dust) (d : Bool) : (script δ d).cost≤255 := by
  have len : (horiz δ d).cells=3 := rfl
  have := vert_cells (δ:=δ) (d:=d)
  rw [script,Script.cost,cost_scalar,cost_scalar,len];omega

theorem pair_exec {a b : Code} {s t u : Mem}
    (one : a.exec s=some t) (two : b.exec t=some u) : (Script.seq a b).exec s=some u :=
  by rw [Script.exec,one,Option.bind_some,two]

theorem run_script (δ : Tie.Dust) (d : Bool)
    (x : entry.reg 10=.scalar q.1) (y : entry.reg 11=.scalar q.2) :
    ∃t,(script δ d).exec entry=some t ∧ t.heap=entry.heap ∧
      t.reg 64=.scalar (point δ d q).1 ∧ t.reg 68=.scalar (point δ d q).2 ∧
      ∀i : Reg,i.val<64 → t.reg i=entry.reg i := by
  have arg : ∀b,entry.reg (reg b)=.scalar (values q b) := by
    intro b;cases b;exact x;exact y
  obtain ⟨a,ex,ha,vx,lo⟩ := run_scalar (horiz δ d) 0 (by change 0+3≤128;decide) arg
  have fresh : ∀b,a.reg (reg b)=.scalar (values q b) :=
    fun b => (lo _ (by cases b <;> decide)).trans (arg b)
  obtain ⟨t,ey,ht,vy,low⟩ := run_scalar (vert δ d) 4
    (by have := vert_cells (δ:=δ) (d:=d);omega) fresh
  rw [eval_horiz] at vx
  rw [eval_vert] at vy
  exact ⟨t,pair_exec ex ey,ht.trans ha,
    (low 64 (by decide)).trans vx,vy,fun i h => (low i (by omega)).trans (lo i h)⟩

end Dye

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
