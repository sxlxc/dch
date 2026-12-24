module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreProgram
import Mathlib.Tactic

/-! Compose the actual PM bridge setup, the certificate repair body, and the compact return walk without forgetting any intermediate peak. -/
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

def fee := openScale+save.cost+loadCaller.cost+320

private theorem bounds (n b p q m : ℕ) (lim : b≤p*(1+n)) :
    q+1+(283*n+10+1+b)+m+4≤(p+q+m+320)*(1+n) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at lim ⊢
  omega

theorem time_bound (d : Bool) (n : ℕ) :
    time d n+loadCaller.cost+4≤fee*(1+n) := by
  exact bounds _ _ _ _ _ (open_time d n)

theorem compose (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (dis : exclusive I) (now : exclusive target_)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (initial : Housing c v₀ φ D dir l r A B I start s.heap)
    (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (ready : route.exec s=some m₀) (at_ : At s m₀ start p bound_ dir L)
    (sent : (stage δ d).Runs (m₀.extend α) (entry.extend (saved m₀ α)) (time d L.length) (s.size+5*L.length+4))
    (run : raw_ raw)
    (core : P₁.Runs entry after (K*raw.time) (s.size+5*L.length+4+K*raw.peak))
    (data : Published c v₀ raw.state φ D s after dir l r A B I start L) :
    ∃a out es loc γ,(operation δ P₁ d).Runs (s.extend α) (a.extend (K:=185) γ)
        (ticks (c:=c) K out L.length+fee*(1+L.length)) (height (c:=c) K s out L.length+5*L.length+4) ∧
      (Specialized.ops c).replace v₀ d (name p) L out ∧ out.state.core.raw=raw.state ∧
      Tagged c out.state target_ freshName_ ∧
      Result c out.state φ D (recover after m₀ α) a dir l r A B es I target_ d L start loc := by
  have ok := initial.1.1.index.choose_spec.legal
  obtain ⟨out,call,eq,ctime,cpeak⟩ := direct state fits fit ok dis legal gone run
  have returned := resumed (raw:=raw) data at_ α
  rw [←eq] at returned
  obtain ⟨es,reg,index,align_,stored,stage⟩ := open_core state fits fit dis legal gone call initial returned
  obtain ⟨a,loc,body,tags,res⟩ := edit_runs (s:=recover after m₀ α) state fits fit dis now legal gone
    call index rfl align_ stored stage returned.arg returned.root returned.packet
    (no_alias state fits legal.exposed initial d) private_
  obtain ⟨γ,completed⟩ := finish_runs (m₀:=m₀) α core body
  have test := at_.test
  rw [decide_eq_false gone] at test
  have result := resolve (δ:=δ) (P₁:=P₁) (d:=d) ready test (Routine.seq_runs 0 sent completed)
  have charge := Nat.mul_le_mul_left K ctime
  have room := Nat.mul_le_mul_left K cpeak
  have upper : (recover after m₀ α).size≤s.size+5*L.length+4+K*raw.peak := core.output_size
  have sky : m₀.size=s.size := by simp [PointerMachine.Store.size,at_.heap]
  have count : out.output.length=(fresh_).length := by
    rw [(Specialized.replace_correct fits fit ok state.rep legal call).ordered,List.length_map]
  have bound := time_bound d L.length
  exact ⟨a,out,es,loc,γ,result.mono (by unfold ticks;omega)
    (by unfold height;omega),call,eq,tags,res⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
