module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDispatch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecAtView
import Mathlib.Tactic

/-! Peel only the two adjacent markers on a shallow edit. The remaining
markers can be consumed as a projected graph until the post-edit pass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open TieBookWrapper (volume values Returned)
open DCH.JoinDelete.Physical (Directory)
variable {P : Invariant} {D E : Directory} {k : ℕ}
open DisjointCoreFront (PerturbedEdit Supplied supplied_replace)
open SpineBack (Output flipUnits)
variable {R A : ℕ}

variable {J : Inputs} {G : Finset Point} {b flip : Bool} {p : Point} {pkt : List Point}

structure Shallow (P : Invariant) (D : Directory) (root : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (k : ℕ) (h : Heap) (x : Data) (p : Point) : Prop where
  graph : AtView D root I K u (charge I x) h x p
  prior : ∃ prior, FundedAt P D root I K u k prior x ∧
    ∀ {b a lo hi}, DisjointCoreFront.Neighbors x b a lo hi → a.pivot.addr = u p → Packed (peeled x lo hi) prior h
  ends : TaggedCuts x
  surface : ¬Deep x (u p)

theorem Shallow.fees (a : Shallow P D root I K u k h x p) :
    k = P.pricing.balance I K x := a.prior.choose_spec.1.amount

theorem Shallow.extra (a : Shallow P D root I K u k h x p) :
    P.holds x I K := a.prior.choose_spec.1.extra

theorem Shallow.guards (a : Shallow P D root I K u k h x p)
    (edit : PerturbedEdit I K b p pkt J G flip) :
    SpineFront.EditGuardsAt x root u h I J K G b flip p pkt := by
  intro f s owned ext info lo hi rows l r y vs post model pts _
  exact a.prior.choose_spec.1.history.guard_rows post model edit pts

def ShallowRuns (P : Invariant) (width : R_core ≤ R) (A : ℕ)
    (code : Bool → Bool → Routine R 10) : Prop :=
  ∀ {D root I K u k h J G side p xs flip f x} {s : Store R 10},
    Shallow P D root I K u k h x p →
    PerturbedEdit I K side p xs J G flip →
    Split s.heap h f →
    s.reg ⟨0, by have := hregs; omega⟩ = .ptr (u p) →
    s.reg ⟨9, by have := hregs; omega⟩ = .ptr root →
    DirStored10 D f (I.points ∪ xs.toFinset) →
    Supplied D f (s.reg ⟨1, by have := hregs; omega⟩) flip xs →
    ∃ t u' k' h' w, (code flip side).Runs s t w (A * (volume I + xs.length) + f.keys.card) ∧
      t.reg ⟨9, by have := hregs; omega⟩ = .ptr root ∧
      Stored P D root J G u' k' h' ∧
      Output flip D I J G p u' t.heap h' f (t.reg ⟨0, by have := hregs; omega⟩) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      w + k' ≤ k + A * (1 + xs.length + (I.report J).length)

def peelPorts (width : R_core ≤ R) : Fin 16 ↪ Fin R :=
  Fin.castLEEmb (by unfold R_core at width;omega)

def processSurface (width : R_core ≤ R) (code : Bool → Bool → Routine R 10)
    (flip side : Bool) : Routine R 10 :=
  .seq (peelPorts width 8) (RegisterMap.program peel (peelPorts width)) (code flip side)

theorem surfaced {width : R_core ≤ R} {code : Bool → Bool → Routine R 10}
    (run : ShallowRuns P width A code) :
    EditRuns P false width (A+25) (processSurface width code) := by
  intro D root I K u k h J G b p xs flip f g x s funds lay ends mask side edit split ptr top dir packet
  obtain ⟨_,a,l,r,_,_,_,_,near,addr,_⟩ := slab_of_edit_at funds.graph edit
  obtain ⟨pre,tail,span⟩ := near.span
  have off : ¬Deep x a.pivot.addr := by rw [addr];exact fun m => Bool.false_ne_true (side.mpr m)
  let e := peelPorts width
  obtain ⟨t,y,prep,sp,packed,ptr',pkt',top',_⟩ := peel_runs
    (s:=RegisterMap.gather e s) lay ends span mask split (by rw [addr];exact ptr) off
  have shallow : Shallow P D root I K u k y x p := by
    refine ⟨neighbor_view funds.graph lay ends span addr off packed,⟨h,funds,?_⟩,
      ends,by rwa [←addr]⟩
    intro d v lo hi n atAddr
    obtain ⟨_,_,span'⟩ := n.span
    obtain ⟨_,rd,L,R,_⟩ := pivot_row lay span
    obtain ⟨_,lk,L',R',_⟩ := pivot_row lay span'
    rw [atAddr,←addr] at lk
    cases Option.some.inj (rd.symm.trans lk)
    exact packed.change (fun i _ => by
      unfold peeled
      rw [Word.ptr.inj (L'.symm.trans L),Word.ptr.inj (R'.symm.trans R)])
  let m := RegisterMap.store e s.reg t
  have reg (j : Fin 16) : m.reg (e j) = t.reg j := RegisterMap.inside ..
  obtain ⟨z,u',k',h',w,body,rootAt,after,out,keep,paid⟩ := run (s:=m) shallow edit sp
    ((reg 0).trans (ptr'.trans ptr)) ((reg 9).trans (top'.trans top)) dir
    (by change Supplied D f (m.reg (e 1)) flip xs;rw [reg,pkt'];exact packet)
  have lifted := RegisterMap.runs peel e s.reg prep
  rw [RegisterMap.store_gather] at lifted
  have go := Routine.seq_runs (e 8) lifted body
  have room := Nat.mul_le_mul_right (volume I + xs.length) (Nat.le_add_right A 25)
  have same : s.size = m.size := by
    change s.heap.keys.card = t.heap.keys.card
    rw [split.eq,sp.eq,Finmap.keys_union,Finmap.keys_union,packed.keys,mask.keys]
  refine ⟨z,u',k',h',_,go.mono le_rfl ?_,rootAt,after,out,keep,?_⟩
  · have bound := body.input_size
    change max s.size _ ≤ _
    rw [same];omega
  rw [Nat.add_mul A 25]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
