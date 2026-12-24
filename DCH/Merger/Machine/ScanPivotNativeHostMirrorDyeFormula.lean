module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCharge
public import DCH.Merger.Machine.ReplaceSymbolicOnline
import Mathlib.Tactic

/-! Compile the finite specialization of one coded mark from its two caller coordinates. The graph only uses addition and multiplication, with a fixed number of scalar constants independent of the domain size. -/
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

abbrev Form := PointerMachine.Expr Bool
def values (u : Point) (axis : Bool) := if axis then u.2 else u.1
def reg (axis : Bool) : Reg := if axis then 11 else 10

def hornerForm (x : Form) : {n : ℕ} → Perturb.Fixed.Vector n → Form
  | 0,_ => .const 0
  | n+1,(a,w) => .binary .add (.const a) (.binary .mul x (hornerForm (n:=n) x w))

theorem horner_eq (x : Form) (v : Bool → ℝ) {n : ℕ} (w : Perturb.Fixed.Vector n) :
    (hornerForm (n:=n) x w).eval v=horner (n:=n) w (x.eval v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ℝ × Perturb.Fixed.Vector n at w
    obtain ⟨a,w⟩ := w
    simp only [hornerForm,Expr.eval,ih,horner,Arithmetic.eval]

theorem horner_cells (x : Form) {n : ℕ} (w : Perturb.Fixed.Vector n) :
    (hornerForm (n:=n) x w).cells=1+n*(3+x.cells) := by
  induction n with
  | zero => simp [hornerForm,Expr.cells]
  | succ n ih =>
    change ℝ × Perturb.Fixed.Vector n at w
    obtain ⟨a,w⟩ := w
    simp only [hornerForm,Expr.cells,ih,Nat.succ_mul]
    omega

def horiz (δ : Tie.Dust) (d : Bool) : Form :=
  .binary .add (.var false) (.const (if d then δ.2.1 else 0))

def raised (δ : Tie.Dust) (d : Bool) : Form :=
  .binary .add (.var true) (.binary .mul (.const (δ.1^2))
    (.binary .add (.binary .mul (.var false) (.var false)) (.const (if d then 0 else δ.1))))

def vert (δ : Tie.Dust) (d : Bool) : Form :=
  let X := horiz δ d
  .binary .add (raised δ d) (.binary .mul (.const (δ.2.2.2^2)) (.binary .add
    (.binary .mul X X) (.binary .mul (.const δ.2.2.2) (hornerForm (n:=6) X δ.2.2.1))))

def point (δ : Tie.Dust) (d : Bool) (q : Point) := Tie.image δ (Tie.mark ∅ d q)

theorem eval_horiz (q : Point) : (horiz δ d).eval (values q)=(point δ d q).1 := by
  cases d <;> rfl

theorem eval_vert (q : Point) : (vert δ d).eval (values q)=(point δ d q).2 := by
  cases d <;> simp [point,Tie.image,Tie.shift,Tie.up,Tie.Mark.score,Tie.mark,
    Tie.Level.score,Tie.Level.side,Tie.Mark.side,Tie.Mark.x,Tie.Mark.y,Perturb.Fixed.move,Perturb.lift,Perturb.Fixed.weight,
    vert,raised,horiz,Expr.eval,Arithmetic.eval,values,horner_eq,pow_two]

theorem vert_cells : (vert δ d).cells≤124 := by
  simp only [vert,raised,horiz,Expr.cells,horner_cells]
  decide

end Dye

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
