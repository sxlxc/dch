module

public import DCH.Merger.Machine.ScanPivotNativeShieldGate
import Mathlib.Tactic

/-! Retaining all unaffected bank entries. An opposite guard cannot reference the removed point when its public successor survives on the same source. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def trim (wallet : Wallet) (d : Bool) (p : Point) : Wallet :=
  fun g => if g=d ∧ (wallet d).map Prod.fst=some p then none else wallet g

def prune (d : Bool) : Wide := .branch (.equal 0 (Relay.key d))
  (ops [.assignment (.clear (Relay.key d)),.assignment (.clear (Relay.value d))]) .skip

theorem other : trim wallet d p (!d)=wallet (!d) := by cases d <;> simp [trim]

theorem sub (h : trim wallet d p g=some (u,x)) : wallet g=some (u,x) := by
  unfold trim at h
  split at h <;> first |contradiction|assumption

theorem prune_exec (arg : s.reg 0=.ptr (loc p)) (tab : Table s.heap I loc f)
    (hp : p∈I.points) (valid : Relay.Valid I wallet) (d : Bool) :
    (prune d).exec (Relay.enter s loc wallet)=some (Relay.enter s loc (trim wallet d p)) := by
  have flag : (Comparison.equal 0 (Relay.key d)).target (Relay.enter s loc wallet)=
      some (decide ((wallet d).map Prod.fst=some p)) := by
    rw [Comparison.target,by_key,show (Relay.enter s loc wallet).reg 0=s.reg 0 from rfl,arg]
    cases h : wallet d with
    | none => simp [Publish.encode]
    | some pair =>
      obtain ⟨u,x⟩ := pair
      have hu := upperVertices_subset _ (mem_upperChain.mp (valid _ _ _ h).1.2)
      have eq : loc p=loc u ↔ u=p := ⟨fun e => tab.keys hu hp e.symm,fun e => e ▸ rfl⟩
      simp [Publish.encode,eq]
  by_cases hit : (wallet d).map Prod.fst=some p
  · simp only [prune,Script.exec,flag,decide_eq_true hit,Option.bind_some,↓reduceIte,ops,Atom.exec,
      Assignment.eval,Option.some.injEq]
    refine same_store ?_ rfl
    intro i
    cases d <;> fin_cases i <;> first |rfl|simp [Store.put,Relay.key,Relay.value,Relay.enter,
      Store.extend,book,trim,hit,Publish.encode];rfl
  · have eq : trim wallet d p=wallet := by funext g;simp [trim,hit]
    simp [prune,Script.exec,flag,hit,eq]

theorem prune_valid (valid : Relay.Valid I wallet) (off : exclusive I)
    (legal : LegalReplace I d p L) (next : Glide.Next I d p y) : Relay.Valid target_ (trim wallet d p) := by
  intro g u x eq
  obtain ⟨high,ray,hx⟩ := valid _ _ _ (sub eq)
  have stay : u≠p := by
    rintro rfl
    obtain rfl := unique_owner off high.1 legal.present
    have hit := sub eq
    simp [trim,hit] at eq
  have survives : x≠p := by
    rcases Relay.Directed.vertices off ray high.1 with rfl|⟨own,cap⟩
    · exact stay
    rintro rfl
    obtain rfl := unique_owner off own legal.present
    obtain ⟨hy,left,right,cut⟩ := next
    have owner : u∈I.side (!(!g)) := by simpa using high.1
    exact (Dual.prev cut legal.present hy).excludes off owner high.2 cap
  exact ⟨⟨keep_side high.1 stay,legal.survivors high.2 stay⟩,
    ray.keep legal survives stay,retains_input hx survives⟩

theorem Test.next (step : Test I d p f wallet) : ∃y,Glide.Next I d p y := by
  obtain ⟨_,_,cut,y,pos,high,_⟩ := step
  obtain ⟨right,rfl⟩ := List.head?_eq_some_iff.mp pos
  exact ⟨y,high,_,_,cut⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
