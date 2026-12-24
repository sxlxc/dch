module

public import DCH.JoinDelete.ExtractorPaired
public import DCH.Merger.Machine.ScanPivotNativePortFinite
import Mathlib.Tactic

/-! The two-book manager with public names, charging initialization, packet reads, bidirectional pointers, edge writes and delivery to the invocation that performs them. -/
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

abbrev Cache := Handle.State ResidentState
abbrev layout := Handle.Rep Books.ops Books.represented
def credit (s : Cache) := Books.potential s.core
def bound (r : ℕ) := 7*r+500
local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

/-- Address permutations describe the same cells in two namespaces. Their finite
support on live locators is implemented by the forward and reverse fields. -/
def opened (I : Inputs) (a : CallResult ResidentState) (π : Equiv.Perm ℕ) :=
  let n := I.left.length+I.right.length
  Handle.make I a π (Port.cost n a) (3*Books.ops.space a.state+300*(1+n)) 0

def edited (s : Cache) (d : Bool) (p : Point) (L : List Point)
    (a : CallResult ResidentState) (π : Equiv.Perm ℕ) :=
  Handle.make (s.input.replace d p L) a π (Port.clock L.length a)
    (Handle.charge s.input+3*Books.ops.space s.core+3*Books.ops.space a.state+
      240+126*L.length+94*a.output.length) 0

def ops : Operations Cache where
  read := Handle.readAt Books.ops
  space s := 3*Books.ops.space s.core+Handle.charge s.input
  create A B ans := ∃a π,Books.ops.create A B a ∧ ans=opened ⟨A,B⟩ a π
  replace s d i L ans := ∃p a π, Handle.readAt Books.ops s i=some p ∧
    Books.ops.replace s.core d (s.names.symm i) L a ∧
    Handle.Kept Books.ops s (s.input.replace d p L) π ∧ ans=edited s d p L a π

private theorem live_bound {n vol r : ℕ} (h : vol≤r*(1+n)) :
    3*vol+4*(1+n)≤bound r*(1+n) := by
  rw [bound,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem create_bound {n t v high vol r : ℕ}
    (h : t+v≤r*(1+n)) (a : high≤r*(1+n)) (k : vol≤r*(1+n)) :
    170*n+204+(18*n+12)+t+(64*n+74)+v≤bound r*(1+n) ∧
    high+(3*vol+300*(1+n))≤bound r*(1+n) := by
  simp only [bound,Nat.add_mul,Nat.mul_assoc]
  constructor <;> omega

private theorem replace_bound {m z t v w r : ℕ}
    (h : t+v≤w+r*(1+m+z)) :
    t+240+126*m+94*z+v≤w+bound r*(1+m+z) := by
  rw [bound,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem peak_bound {n m z high before after k r : ℕ}
    (h : high≤r*(1+n+m)) (a : before≤r*(1+n)) (b : after≤r*(1+k))
    (grow : k+1=n+m) (out : z≤k) :
    high+(4*(1+n)+3*before+3*after+240+126*m+94*z)≤bound r*(1+n+m) := by
  have x := a.trans (Nat.mul_le_mul_left r (show 1+n≤1+n+m by omega))
  have y := b.trans (Nat.mul_le_mul_left r (show 1+k≤1+n+m by omega))
  rw [bound,Nat.add_mul,Nat.mul_assoc]
  omega

theorem spec : Merger.Spec ops layout credit cap_ where
  locators s I loc h := (Handle.specification Books.spec).locators _ _ _ h
  live s I loc represented := by
    obtain ⟨id,_,raw,ready,_⟩ := represented
    have live := Books.live_bound ready
    change 3*Books.ops.space s.core+Handle.charge s.input≤_
    rw [id,Handle.charge,Nat.add_assoc 1]
    rw [Nat.add_assoc 1] at live
    exact live_bound live
  create_total I legal := by
    obtain ⟨a,run⟩ := Books.create_total legal
    exact ⟨_,a,Equiv.refl _,run,rfl⟩
  create_correct I legal result go := by
    obtain ⟨a,π,run,rfl⟩ := go
    obtain ⟨raw,ready,out,time,peak⟩ := Books.spec.create_correct _ legal _ run
    have room := Books.live_bound ready
    rw [Nat.add_assoc 1] at time peak room
    refine ⟨⟨π ∘ raw.locate,ops.read (opened I a π).state⟩,
      ⟨rfl,rfl,raw,ready,fun _ _ => rfl⟩,?_,?_⟩
    · change a.output.map π=_
      rw [out,List.map_map]
    · rw [Nat.add_assoc 1]
      exact create_bound time peak room
  replace_total s I loc represented d p L legal := by
    have found := Handle.lookup Books.spec represented legal.exposed
    obtain ⟨_,_,raw,ready,names⟩ := represented
    obtain ⟨a,run⟩ := Books.replace_total ready legal
    refine ⟨_,p,a,s.names,found,?_,fun _ _ _ _ _ => rfl,rfl⟩
    rw [names p legal.exposed,Equiv.symm_apply_apply]
    exact run
  replace_correct s I loc represented d p L legal result go := by
    have found := Handle.lookup Books.spec represented legal.exposed
    obtain ⟨id,_,raw,ready,names⟩ := represented
    obtain ⟨x,a,π,value,run,kept,rfl⟩ := go
    obtain rfl := Option.some.inj (found.symm.trans value)
    rw [names p legal.exposed,Equiv.symm_apply_apply] at run
    obtain ⟨next,posted,out,same,work,peak⟩ := Books.spec.replace_correct _ _ _ ready _ _ _ legal _ run
    let J := I.replace d p L
    refine ⟨⟨π ∘ next.locate,ops.read (edited s d p L a π).state⟩,?_,?_,?_,?_,?_⟩
    · refine ⟨?_,rfl,next,posted,fun _ _ => rfl⟩
      change s.input.replace d p L=_
      rw [id]
    · change a.output.map π=_
      rw [out,List.map_map]
    · intro q vis still
      change π (next.locate q)=loc.locate q
      rw [same q vis still,names q vis]
      rw [id] at kept
      exact kept _ _ ((Books.spec.locators _ _ _ ready).2 q vis) (by rw [id]; exact vis) still
    · simp only [edited,Handle.make,List.length_map]
      exact replace_bound work
    · have prev := Books.live_bound ready
      have post := Books.live_bound posted
      have cnt : a.output.length≤RimDelete.count J := by
        rw [out,List.length_map]
        exact (List.length_filter_le _ _).trans (RimDelete.visible_count _)
      rw [Nat.add_assoc 1] at prev post
      rw [Nat.add_assoc 1 I.left.length I.right.length] at peak
      simp only [edited,Handle.make,Handle.charge,id,Nat.add_assoc 1 I.left.length I.right.length]
      exact peak_bound peak prev post (RimDelete.count_delta
        (Merger.Physical.PaperReplace.Direct.Symbolic.Rep.legal ready) legal) cnt

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
