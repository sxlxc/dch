module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorIssued
import Mathlib.Tactic

/-! A common bound for switching edits. The prefix includes dispatch, reading the two guard pairs, retrieving incident records and building the four real bypass banks. The remaining hypothesis starts after those actions. -/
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

def rate (K : ℕ) := charge K + overhead + 4

theorem amortized (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (legal : LegalReplace I d p L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out) (K : ℕ) (s : Local) :
    ticks (c:=c) K out L.length+overhead+K*out.state.phi≤K*v₀.phi+rate K*(1+L.length+(fresh_).length) ∧
    height (c:=c) K s out L.length+4≤s.size+rate K*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨a,b⟩ := cost state fits fit ok legal run K s
  have inc (x : ℕ) (hx : 1≤x) : charge K*x+overhead+4≤rate K*x := by
    have := Nat.mul_le_mul_left (overhead+4) hx
    rw [rate,add_assoc (charge K) overhead 4,Nat.add_mul];omega
  have p₁ := inc (1+L.length+(fresh_).length) (by omega)
  have p₂ := inc (1+I.left.length+I.right.length+L.length) (by omega)
  constructor <;> omega

theorem operation_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (legal : LegalReplace I d p L)
    (initial : Housing c v₀ φ D dir l r A B I start s.heap)
    (v : View heap_ φ s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (tail : Tail P₁ K c v₀ φ D s dir l r A B I start d p L) (α : Fin 185 → Word) :
    ∃a out loc work peak γ,
      (operation P₁ d).Runs (s.extend α) (a.extend (K:=185) γ) work peak ∧
      (Specialized.ops c).replace v₀ d (name p) L out ∧
      Tagged c out.state target_ freshName_ ∧
      (∃t es,Result c out.state φ D t a dir l r A B es I target_ d L start loc) ∧
      work+K*out.state.phi≤K*v₀.phi+rate K*(1+L.length+(fresh_).length) ∧
      peak≤s.size+rate K*(1+I.left.length+I.right.length+L.length) := by
  have ok := initial.1.1.index.choose_spec.legal
  by_cases keep : p∈L
  · obtain ⟨a,out,exec,call,tags,result⟩ := idle_runs (es:=[]) state fits legal keep initial arg root packet P₁ α
    obtain ⟨paid,space⟩ := amortized state fits fit ok legal call K s
    exact ⟨a,out,start,_,_,α,exec,call,tags,⟨s,[],result⟩,
      le_trans (Nat.add_le_add (show 18≤ticks (c:=c) K out L.length+overhead by unfold ticks;omega) le_rfl) paid,
      le_trans (show s.size≤height (c:=c) K s out L.length+4 by unfold height;omega) space⟩
  obtain ⟨u,exec,at_⟩ := route_exec initial legal arg root packet
  obtain ⟨entry,sent,args⟩ := issue state fits fit ok dis legal keep v at_ packet α
  obtain ⟨raw,t,run,core,post⟩ := tail entry args
  obtain ⟨a,out,es,loc,γ,go,call,_,tags,res⟩ := compose state fits fit dis now legal keep initial
    private_ exec at_ sent run core post
  exact ⟨a,out,loc,_,_,γ,go,call,tags,⟨_,es,res⟩,amortized state fits fit ok legal call K s⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
