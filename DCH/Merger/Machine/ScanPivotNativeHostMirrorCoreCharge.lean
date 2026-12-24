module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCompose
import Mathlib.Tactic

/-! One 195-register, nine-field program from entry to return. The remaining repair hypothesis begins at the actual post-splice bridge scene. The cost of constructing the coded packet and the splice itself are independent of the scale parameters. -/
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

def rate (K : ℕ) := charge K+fee+5

private theorem extra (a b x y n t : ℕ) (paid : a≤b+x*t) (larger : n≤t) :
    a+y*n≤b+(x+y+5)*t := by
  have := Nat.mul_le_mul_left y larger
  rw [Nat.add_mul,Nat.add_mul];omega

private theorem reserve (a b x y n t : ℕ) (paid : a≤b+x*t) (larger : n+1≤t) :
    a+5*n+4≤b+(x+y+5)*t := by
  rw [Nat.add_mul,Nat.add_mul];omega

theorem amortized (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (legal : LegalReplace I d p L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out) (K : ℕ) (s : Local) :
    ticks (c:=c) K out L.length+fee*(1+L.length)+K*out.state.phi≤K*v₀.phi+rate K*(1+L.length+(fresh_).length) ∧
    height (c:=c) K s out L.length+5*L.length+4≤s.size+rate K*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨a,b⟩ := cost state fits fit ok legal run K s
  rw [add_right_comm _ (fee*(1+L.length))]
  exact ⟨extra _ _ _ fee _ _ a (Nat.le_add_right ..),reserve _ _ _ fee _ _ b (by omega)⟩

def Repair (δ : Tie.Dust) (P₁ : Routine 192 9) (K : ℕ) (c : Specialized.Setting)
    (v₀ : Labelled.Manager c.inner) (φ : Names) (D : Physical.Directory) (s : Local)
    (dir l r : ℕ) (A B : List Cell) (I : Inputs) (start : Point → ℕ) (d : Bool) (p : Point)
    (L : List Point) : Prop :=
  ∀entry,p∉L →
    Nonempty (Opened v₀.core.raw.store.source φ s.heap d (c.code.top (c.outer.pad I) ∅ p)
      (L.map (c.code.cell ∅ d)) entry) →
    (∃(u : Local) (α : Fin 185 → Word),At s u start p (φ (address c v₀ I p)) dir L ∧
      (stage δ d).Runs (u.extend α) (entry.extend (saved u α)) (time d L.length) (s.size+5*L.length+4)) →
    ∃raw t,(Bordered.ops c.inner).replace v₀.core.raw d (address c v₀ I p)
      (L.map (c.code.cell ∅ d)) raw ∧
      P₁.Runs entry t (K*raw.time) (s.size+5*L.length+4+K*raw.peak) ∧
      Published c v₀ raw.state φ D s t dir l r A B I start L

theorem operation_runs (eq : c.code.send=Tie.image δ) (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (legal : LegalReplace I d p L)
    (initial : Housing c v₀ φ D dir l r A B I start s.heap)
    (v : Resident hidden_ φ s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (tail : Repair δ P₁ K c v₀ φ D s dir l r A B I start d p L) (α : Fin 185 → Word) :
    ∃a out loc work peak γ,
      (operation δ P₁ d).Runs (s.extend α) (a.extend (K:=185) γ) work peak ∧
      (Specialized.ops c).replace v₀ d (name p) L out ∧
      Tagged c out.state target_ freshName_ ∧
      (∃t es,Result c out.state φ D t a dir l r A B es I target_ d L start loc) ∧
      work+K*out.state.phi≤K*v₀.phi+rate K*(1+L.length+(fresh_).length) ∧
      peak≤s.size+rate K*(1+I.left.length+I.right.length+L.length) := by
  have ok := initial.1.1.index.choose_spec.legal
  by_cases keep : p∈L
  · obtain ⟨a,out,exec,call,tags,result⟩ := idle_runs (es:=[]) state fits legal keep initial arg root packet δ P₁ α
    obtain ⟨paid,space⟩ := amortized state fits fit ok legal call K s
    exact ⟨a,out,start,_,_,α,exec,call,tags,⟨s,[],result⟩,
      le_trans (Nat.add_le_add (show 18≤ticks (c:=c) K out L.length+fee*(1+L.length) by unfold ticks;omega) le_rfl) paid,
      le_trans (show s.size≤height (c:=c) K s out L.length+5*L.length+4 by unfold height;omega) space⟩
  obtain ⟨u,exec,at_⟩ := route_exec initial legal arg root packet
  obtain ⟨entry,sent,args⟩ := stage_runs eq state fits fit ok dis legal keep v at_ packet α
  obtain ⟨raw,t,run,core,post⟩ := tail entry keep args ⟨u,α,at_,sent⟩
  obtain ⟨a,out,es,loc,γ,go,call,_,tags,res⟩ := compose state fits fit dis now legal keep initial
    private_ exec at_ sent run core post
  exact ⟨a,out,loc,_,_,γ,go,call,tags,⟨_,es,res⟩,amortized state fits fit ok legal call K s⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
