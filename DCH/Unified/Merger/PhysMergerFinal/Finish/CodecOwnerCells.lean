module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCutLayers
import Mathlib.Tactic

/-! The two bridge corrections change only the destination words of each unmasked owner row. -/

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

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

def Unmasked (x : Data) (h : Heap) (o : OwnerRec) (site : ℕ) :=
  ∃ row, h.lookup o.addr = some row ∧ GraphRows.rewind x o.addr row = ownerRow o site

theorem rewrite_low (r : Row) (m : j.val < 6) (word : Word) :
    GraphRows.rewind x i (Function.update r j word) =
      Function.update (GraphRows.rewind x i r) j word := by
  funext k
  by_cases e : k = j
  · subst k
    have n : ¬ GraphRows.port x i j := fun p => m.not_ge p.high
    simp [GraphRows.rewind,n]
  simp [GraphRows.rewind,e]

theorem reissued (o : OwnerRec) (l r : Loc) (site : ℕ) :
    Function.update (Function.update (ownerRow o site) 0 (.ptr l.node)) 1 (.ptr r.node) =
      ownerRow (reassigned o l r) site := by
  funext j
  fin_cases j <;> rfl

include stk
theorem Stock.unmask (logic : Logical x I K u) (plan : Planned x y J G a.pivot d reg k done_ opt)
    (mo : o ∈ DisjointCoreFront.owners x) (e : new_.addr = o.addr)
    (agree : o.dst d = a.pivot → new_ = o)
    (has : Unmasked x current new_ i) : Unmasked x (Applied current opt) (amend opt new_) i := by
  cases opt with
  | none => exact has
  | some z =>
    obtain ⟨_,paths,good,l,r,item,_,_,_,hit,_⟩ := plan
    have in_ : z.old ∈ byContact x a.pivot d := by rw [good];simp
    obtain ⟨old,tag⟩ := Finset.mem_filter.mp in_
    obtain ⟨_,_,live,_⟩ := stk.valid
    obtain ⟨spec,ll',rr'⟩ := hit.spec
    have all : [z.l,z.r,z.old.leftSrc,z.old.rightSrc] ⊆ y.all := by
      rw [←ll',←rr'];exact spec.members
    simp only [List.cons_subset,List.nil_subset,and_true] at all
    obtain ⟨left,right,src,dst⟩ := all
    have pos (j) (w : Loc) (m : w ∈ y.all) (p : Via done_ w j) : some j ≠ some new_.addr :=
      mt Option.some.inj (by rw [stk.indexed m p,e];exact stk.index_owner m mo)
    obtain ⟨row,rd,prev⟩ := has
    rw [Unmasked,amend_addr]
    simp only [Applied,Refit.retie,updField_lookup_ne _ _ (pos _ _ left paths.left),
      updField_lookup_ne _ _ (pos _ _ right paths.right),
      updField_lookup_ne _ _ (pos _ _ src paths.before),
      updField_lookup_ne _ _ (pos _ _ dst paths.after)]
    by_cases eq : new_.addr = z.old.addr
    · have same := owner_injective live.graph logic mo (List.mem_toFinset.mp old) (e.symm.trans eq)
      have hit : new_ = z.old := (agree (same.symm ▸ tag)).trans same
      rw [←eq]
      refine ⟨_,updField_lookup_self _ _ (updField_lookup_self _ _ rd),?_⟩
      rw [rewrite_low _ (by decide),rewrite_low _ (by decide),prev,reissued]
      simp only [hit,amend,ite_true]
      rfl
    have ne : new_ ≠ z.old := fun same => eq (congrArg OwnerRec.addr same)
    rw [updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm eq)),
      updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm eq)),amend,ite_eq_right ne]
    exact ⟨_,rd,prev⟩

include w pro
theorem Repaired.owner_body (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h) (mo : o ∈ DisjointCoreFront.owners x)
    (rd : base.lookup o.addr = some (ownerRow o i)) :
    (GraphRows.body (Codec.candidate x y ll rr stream) (finalHeap win D I J G u' p q)).lookup
      o.addr = some (ownerRow (reowner ll rr o) i) := by
  obtain ⟨_,phase,left,right⟩ := w.prior
  have logic := phase.ready.inside.layout.logical
  have m : o.addr ∈ Codec.region x := List.mem_append_right _ (owner_in mo)
  obtain ⟨row,lk,eq⟩ := kept_region live ov m rd
  obtain ⟨off,free⟩ := zone_off live.graph.unique m
  obtain ⟨keep,out⟩ := w.intact (zone_id m _) free
  have before : Unmasked x done_ o i := ⟨_,keep.trans lk,eq⟩
  have first := stk.unmask logic left mo rfl (fun _ => rfl) before
  have agree (dest : o.dst true = a.pivot) : amend ll o = o := by
    obtain ⟨_,pad,cert,_⟩ := logic.geometry.exists
    refine left.ignore phase.ready.inside.layout mo ?_ rfl
    change o.right = a.pivot at dest
    change o.left ≠ a.pivot
    intro west
    have lt := (owner_span live.graph cert.bare pad.legal mo).1.2.2.1
    rw [west,dest] at lt
    exact lt.false
  obtain ⟨row',lookup,ok⟩ := stk.unmask logic right mo (amend_addr ..) agree first
  rw [amend_addr,amend_addr] at lookup ok
  rw [w.read_region stk m ((pro.outside out off).trans lookup),ok]
  rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
