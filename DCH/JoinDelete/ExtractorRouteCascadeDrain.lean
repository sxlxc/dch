module

public import DCH.JoinDelete.ExtractorRouteCascadeScan
import Mathlib.Tactic

/-! Clean up directly on stacks of base addresses, with no repeated traversal of the surviving prefix. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh
variable {g : Route} {cur last mid : Cursor} {live : Point → Bool} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

/-- Copy a packet into the caller's list area. Per occurrence, read the
base and next pointers, allocate and cons, then reverse the new segment
onto the pending stack. The fixed part covers setup and the end tests. -/
def stageCost (n : ℕ) := 10*n+6

/-- A report starts at the returned pointer and is copied by following
field one. The list area holds base addresses, never coordinates. -/
def PacketAt (s : Cursor) (cs : List Cell) :=
  s.mem.reg 0=head cs ∧ Chain s.mem.heap 1 cs

/-- Iterative cleanup with two stacks of addresses. The counters are
work and allocated list cells. The main store, including the mergers,
fits in the common bound H. The final output reversal is charged by
the caller. Each visit charges a pop, bit read and branch, and either
relinks the cell or passes the base to the dispatch program. -/
inductive Drain (g : Route) (live : Point → Bool) (H : ℕ) :
    Cursor → List ℕ → List ℕ → Cursor → List ℕ → ℕ → ℕ → Prop where
  | done (space : cur₁.capacity≤H) : Drain g live H cur₁ [] acc₁ cur₁ acc₁ 1 0
  | keep (room : cur₁.capacity≤H) (bit : g.Probe cur₁ p₁ false)
      (tail : Drain g live H cur₁ todo (g.dir.base p₁::acc₁) last₁ out time nodes₁) :
      Drain g live H cur₁ (g.dir.base p₁::todo) acc₁ last₁ out (8+time) nodes₁
  | drop (room : cur₁.capacity≤H) (bit : g.Probe cur₁ p₁ true)
      (go : g.call live cur₁ p₁ mid₁ cells₁) (space : mid₁.peak≤H)
      (fresh : PacketAt mid₁ cells₁)
      (tail : Drain g live H mid₁ (cells₁.map Cell.base++todo) acc₁ last₁ out time nodes₁) :
      Drain g live H cur₁ (g.dir.base p₁::todo) acc₁ last₁ out
        (8+(mid₁.work-cur₁.work)+stageCost cells₁.length+time) (cells₁.length+nodes₁)

variable {H : ℕ}

theorem Scanned.drain (scan : Scanned g live cur pending acc last result visits deaths generated)
    (cap : cur.capacity≤H) (peak : cur.peak≤H) :
    last.capacity≤H ∧ last.peak≤H ∧ cur.work≤last.work ∧
    ∀todo z' out cost nodes₁,Drain g live H last todo (result.map g.dir.base) z' out cost nodes₁ →
      Drain g live H cur (pending.map g.dir.base++todo) (acc.map g.dir.base) z' out
        (last.work-cur.work+8*visits+10*generated+6*deaths+cost) (generated+nodes₁) := by
  induction scan with
  | nil => exact ⟨cap,peak,le_rfl,fun _ _ _ _ _ t => by simpa using t⟩
  | keep bit _ ih =>
    obtain ⟨a,b,c,tail⟩ := ih cap peak
    refine ⟨a,b,c,?_⟩
    intro todo z' out cost nodes₁ cont
    have step := Drain.keep cap bit (tail todo z' out cost nodes₁ cont)
    simp only [List.map_cons,List.cons_append]
    convert step using 1
    omega
  | drop bit del _ _ one two =>
    obtain ⟨ok,seen,cs,call,data⟩ := del
    obtain ⟨_,_,hd,chain,_,bases⟩ := call.exposed seen
    obtain ⟨_,c₀,s₀,m₀⟩ := call.budget ok
    have fresh := s₀.trans (max_le peak cap)
    obtain ⟨c₁,s₁,m₁,prefix_⟩ := one (c₀.trans cap) fresh
    obtain ⟨c₂,s₂,m₂,suffix_⟩ := two c₁ s₁
    refine ⟨c₂,s₂,m₀.trans (m₁.trans m₂),?_⟩
    intro todo z' out cost nodes₁ cont
    have rest := suffix_ todo z' out cost nodes₁ cont
    have body := prefix_ _ _ _ _ _ rest
    have eq : cs.map Cell.base=(cs.map Cell.point).map g.dir.base := by
      rw [List.map_map]; exact List.map_congr_left bases
    rw [data] at eq
    rw [←eq] at body
    have len := congrArg List.length data
    rw [List.length_map] at len
    have step := Drain.drop cap bit call fresh ⟨hd,chain⟩ body
    simp only [List.map_cons,List.cons_append]
    unfold stageCost at step
    convert step using 1 <;> omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
