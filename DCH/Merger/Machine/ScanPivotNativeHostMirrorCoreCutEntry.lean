module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutStage
import Mathlib.Tactic

/-! Public entry through Remove, Apply Shortcuts and the two retained clipped wings. Neither the clipped finger nor the changing interval is supplied to this program. -/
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
namespace Shortcuts

def fee := Core.fee+cuttingRate

theorem time_bound (d : Bool) (n : ℕ) :
    time d n+loadCaller.cost+4≤fee*(1+n) := by
  have upper := Core.time_bound d n
  rw [fee,Nat.add_mul]
  unfold time setupTime processTime
  unfold Core.time Core.setupTime openTime at upper
  omega

def enter (δ : Tie.Dust) (d : Bool) : Big :=
  .seq 0 ((route.code 0).bank 185) (.branch (.equal 6 7) Mirror.idle (stage δ d))

/-- The entry program compares the public handle against the packet
head, then follows the reverse pointer at field seven. Its proof does
not require an unchanged copy of any private source shell. -/
def Access (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (φ : Names) (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (start : Point → ℕ) (h : Storage) : Prop :=
  Stored D dir l r A B I start h ∧ Reverse h (φ ∘ address c v₀ I) start I

theorem access (prior : Housing c v₀ φ D dir l r A B I start h) :
    Access c v₀ φ D dir l r A B I start h := ⟨prior.1,prior.2.1.back⟩

theorem Access.route_exec (prior : Access c v₀ φ D dir l r A B I start s.heap)
    (legal : LegalReplace I d p L) (arg : s.reg 0=.ptr (start p))
    (root : s.reg 9=.ptr dir) (packet : Packet D s.heap L (s.reg 1)) :
    ∃t,route.exec s=some t ∧ At s t start p bound_ dir L := by
  obtain ⟨u,go,heap,addr,values,home,test⟩ := Init.compareHead_exec prior.1 arg packet legal
  let t := u.put 2 (.ptr bound_)
  have load_ : (load 0 7 2).exec u=some t :=
    load_exec (addr.trans arg) (by rw [heap];exact prior.2 _ (Tie.visible_point legal.exposed))
  refine ⟨t,by simp only [route,Script.exec,go,Option.bind_some,load_],heap,addr.trans arg,rfl,values,
    home.trans root,?_⟩
  exact test

theorem enter_runs (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (fit : (target_).points⊆c.domain)
    (dis : exclusive I) (legal : LegalReplace I d p L) (gone : p∉L)
    (initial : Access c v₀ φ D dir l r A B I start s.heap)
    (v : Deck v₀.core.raw.store φ s.heap d) (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃u entry,(enter δ d).Runs (s.extend α) (entry.extend (saved u α))
        (time d L.length+18) (s.size+14*L.length+18) ∧
      At s u start p bound_ dir L ∧ Nonempty (Landing v tip_ data_ entry) ∧
      time d L.length+18≤(fee+18)*(1+L.length) := by
  have ok := initial.1.1.index.choose_spec.legal
  obtain ⟨u,exec,at_⟩ := initial.route_exec legal arg root packet
  obtain ⟨entry,sent,args⟩ := stage_runs eq state fits fit ok dis legal gone v at_ packet α
  have test := at_.test
  rw [decide_eq_false gone] at test
  have open_ := (route.code 0).bank_runs α (route.sound 0 exec).1
  have decl : (Comparison.equal 6 7).target (u.extend α)=some false := test
  have both := Routine.seq_runs 0 open_ (Routine.branch_runs (P:=Mirror.idle) (Q:=stage δ d) decl sent)
  have limit : route.cost≤16 := by decide
  have sky : u.size=s.size := by simp [PointerMachine.Store.size,at_.heap]
  have bound := time_bound d L.length
  refine ⟨u,entry,both.mono (by omega) ?_,at_,args,?_⟩
  · change max s.size (max u.size (s.size+14*L.length+18))≤_
    omega
  rw [Nat.add_mul];omega

end Shortcuts

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
