module

public import DCH.JoinDelete.ExtractorRouteCascadeDelete
import Mathlib.Tactic

/-! A history of deletions whose public arguments and reports are only base locators. -/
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

local notation "live_" => (markBit live p)
local notation "running_" => CleanRun (g.purgeStep live_) live_ mid (cells.map Cell.point)
  [] last L.reverse visits deaths generated
local notation "before_" => remainingSet (g.store cur) live
local notation "after_" => remainingSet (g.store last) live_
local notation "reply_" => newlyVisible (before_) (Finset.erase before_ p)

def answers : Finset Point → List Point → List (List Point)
  | _,[] => []
  | S,p::ps => newlyVisible S (S.erase p)::answers (S.erase p) ps

def outputSize (packets : List (List Point)) := (packets.map List.length).sum

def encoded (g : Route) (packets : List (List Point)) := packets.map (List.map g.dir.base)

def switchedOff : (Point → Bool) → List Point → Point → Bool
  | f,[] => f
  | f,p::ps => switchedOff (markBit f p) ps

/-- Arguments and returned packets consist of base locators. The list
area is reusable after the caller has consumed the packet. -/
inductive Session (g : Route) :
    Cursor → (Point → Bool) → List ℕ → Cursor → List (List ℕ) → ℕ → ℕ → Prop where
  | nil {s₁ : Cursor} {f} : Session g s₁ f [] s₁ [] 0 s₁.room
  | cons {s₁ s₂ s₃ f p₁ ps L₁ ls cost alloc time peak}
      (step : g.Execute f s₁ p₁ s₂ L₁ cost alloc)
      (tail : Session g s₂ (markBit f p₁) ps s₃ ls time peak) :
      Session g s₁ f (g.dir.base p₁::ps) s₃ (L₁::ls) (cost+time) (max (s₁.room+alloc) peak)

def Route.Settled (g : Route) (live : Point → Bool) (cur : Cursor) :=
  g.Valid live cur ∧ CleanTop (g.store cur) live ∧ g.localMarks live

def Eligible (live : Point → Bool) (cur : Cursor) (ps : List Point) :=
  ps.Nodup ∧ ∀q∈ps,q∈leafPoints cur.cells ∧ live q=true

variable {ps : List Point}

theorem Eligible.after (old : Eligible live cur (p::ps)) (ok : g.Valid live cur)
    (change : after_=(before_).erase p) : Eligible live_ last ps := by
  obtain ⟨away,nd⟩ := List.nodup_cons.mp old.1
  refine ⟨nd,?_⟩
  intro q hq
  have ne : q≠p := fun e => away (e ▸ hq)
  obtain ⟨here,on_⟩ := old.2 q (List.mem_cons_of_mem _ hq)
  have hit : q∈after_ := by
    rw [change]
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ here),on_⟩⟩
  obtain ⟨mem,bit⟩ := Finset.mem_filter.mp hit
  have first := Finset.disjoint_left.mp ok.1.path.first here
  have second := Finset.disjoint_left.mp ok.1.path.second (Finset.mem_union_left _ here)
  exact ⟨(Finset.mem_union.mp ((Finset.mem_union.mp mem).resolve_right second)).resolve_right first,bit⟩

private theorem add_bill {a b e x y r k m n : ℕ} (one : a+y≤x+r*(1+k))
    (rest : b+e≤y+r*(m+n)) : a+b+e≤x+r*(m+1+(k+n)) := by
  simp only [Nat.mul_add,Nat.mul_one] at *
  omega

theorem Route.historyAux {r : ℕ} (hr : unit_=r)
    (initial : g.Settled live cur) (legal : Eligible live cur ps) :
    ∃last cost peak,
      Session g cur live (ps.map g.dir.base) last (encoded g (answers before_ ps)) cost peak ∧
      g.Settled (switchedOff live ps) last ∧
      remainingSet (g.store last) (switchedOff live ps)=(before_) \ ps.toFinset ∧
      cost+g.balance r (switchedOff live ps) last≤
        g.balance r live cur+(3*r+34)*(ps.length+outputSize (answers before_ ps)) ∧
      peak≤cur.room+g.domain.card := by
  induction ps generalizing live cur with
  | nil =>
    refine ⟨cur,0,cur.room,.nil,initial,?_,?_,Nat.le_add_right ..⟩
    · simp [switchedOff]
    simp [switchedOff,outputSize,answers]
  | cons p ps ih =>
    obtain ⟨here,alive⟩ := legal.2 p List.mem_cons_self
    obtain ⟨m,cost,alloc,step,valid,clean,same,change,_,fee,space,size⟩ :=
      Route.delete initial.1 initial.2.1 initial.2.2 here alive
    obtain ⟨last,time,peak,tail,final_,done_,rest,cap⟩ :=
      ih (cur:=m) ⟨valid,clean,same⟩ (legal.after initial.1 change)
    rw [change] at tail done_ rest
    rw [hr] at fee
    refine ⟨last,_,_,.cons step tail,final_,?_,?_,?_⟩
    · rw [switchedOff,done_]
      ext q
      simp only [Finset.mem_sdiff,Finset.mem_erase,List.toFinset_cons,Finset.mem_insert]
      exact ⟨fun h => ⟨h.1.2,fun a => a.elim h.1.1 h.2⟩,
        fun h => ⟨⟨fun a => h.2 (.inl a),h.1⟩,fun a => h.2 (.inr a)⟩⟩
    · simp only [switchedOff,List.length_cons,answers,outputSize,List.map_cons,List.sum_cons]
      exact add_bill fee rest
    have fits : (g.store cur).card≤g.domain.card := Finset.card_le_card initial.1.1.path.cover
    omega

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
