module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreLaunch
import Mathlib.Tactic

/-! Place the finite marking, capture and splice program between the compact routing and the remaining certificate update. No loaded address or packet enters through a side channel. -/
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

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

namespace Core
def active (δ : Tie.Dust) (P₁ : Routine 192 9) (d : Bool) : Big := .seq 0 (stage δ d) (finish P₁ d)

def operation (δ : Tie.Dust) (P₁ : Routine 192 9) (d : Bool) : Big :=
  .seq 0 ((route.code 0).bank 185) (.branch (.equal 6 7) idle (active δ P₁ d))

theorem resolve (ok : route.exec s=some m₀)
    (test : (Comparison.equal 6 7).target m₀=some false) {t : Wide}
    (body : (active δ P₁ d).Runs (m₀.extend α) t work peak) :
    (operation δ P₁ d).Runs (s.extend α) t (work+18) (max s.size (max m₀.size peak)) := by
  have open_ := (route.code 0).bank_runs α (route.sound 0 ok).1
  have decl : (Comparison.equal 6 7).target (m₀.extend α)=some false := test
  have both := Routine.seq_runs 0 open_ (Routine.branch_runs (P:=idle) (Q:=active δ P₁ d) decl body)
  have limit : route.cost≤16 := by decide
  exact both.mono (by omega) le_rfl

theorem idle_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (legal : LegalReplace I d p L) (keep : p∈L)
    (prior : Housing c v₀ ρ D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (δ : Tie.Dust) (P : Routine 192 9) (α : Fin 185 → Word) :
    ∃t out,(operation δ P d).Runs (s.extend α) (t.extend α) 18 s.size ∧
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
  have lifted : (Comparison.equal 6 7).target (u.extend α)=some true := test
  have act := Routine.seq_runs 0 (((route.code 0).bank_runs α (route.sound 0 go).1))
    (Routine.branch_runs (P:=idle) (Q:=active δ P d) lifted (((assign (.clear 0)).code 0).bank_runs α tiny))
  obtain ⟨tags,result⟩ := Zip.idle (es:=es) (s:=u) state fits legal keep run (by rw [e.heap];exact prior)
  have sz : u.size=s.size := by simp [PointerMachine.Store.size,e.heap]
  exact ⟨_,_,act.mono (by decide) (by change max s.size (max u.size u.size)≤s.size;omega),run,tags,preserves e.heap result⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
