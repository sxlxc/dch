module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Payment
import Mathlib.Tactic

/-! An indexed interval contains precisely the consecutive clear
positions between the two stamped guard addresses, including both. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


variable {r₀ : Scratch} {input : Triple} {events : List Event} {W : EdgeWindows S (discretize T H)}
  {B : ℕ} {pre : List Loc}

open Decode (Op Forest Inventory link)


def full (vs : List Loc) : Span := ⟨0,vs.length-1⟩

structure Corridor (x : Data) (sd : Bool) (h : Heap) (τ : Params) (vs : List Loc) : Prop where
  path : Build.Route h vs
  lane : vs ⊆ x.lane sd
  sorted : vs.Pairwise (fun a b => (a.eval τ).1 < (b.eval τ).1)
  edges : ∀ v : ColumnRay.Window, v.all = vs → Ribbon.Gap x sd v.l v.r

def Available (x : Data) (sd : Bool) (h : Heap) (τ : Params) (g : Heap) (j : Job S T H) (B : ℕ) :=
  ∃ pre b, Corridor x (!sd) h τ (pre ++ [b]) ∧
    field g j.z.addr 7 = .ptr (Build.first pre b).addr ∧ field g j.z.addr 8 = .ptr b.addr ∧
    Matches τ (pre ++ [b]) (full (pre ++ [b])) j ∧ pre.length + 1 ≤ B

theorem Available.move (ok : Available x sd h τ g j B) (l : field base j.z.addr 7 = field g j.z.addr 7)
    (r : field base j.z.addr 8 = field g j.z.addr 8) : Available x sd h τ base j B := by
  obtain ⟨pre,b,co,p,q,rest⟩ := ok
  exact ⟨_,_,co,l.trans p,r.trans q,rest⟩

theorem Corridor.route (co : Corridor x sd h τ vs) (inc : Seed.Contains h g) : Build.Route g vs := by
  refine ⟨co.path.1,?_⟩
  intro a b pre post eq
  exact (co.path.2 _ _ _ _ eq).mono inc

theorem Corridor.build (co : Corridor x sd h τ (pre ++ [b])) {builder : Splitter.Mem}
    (inc : Seed.Contains h g)
    (rep : Splitter.OpenTreeRep builder xs n o g) (lab : Exact.Labels xs (pre ++ [b])) :
    Index x sd h τ (pre ++ [b]) xs o ∧ Leads (init z builder.reg) xs (full (pre ++ [b])) ∧
      o.keys.card ≤ 2*(pre.length+1) := by
  have len := congrArg List.length lab
  simp only [List.length_map,List.length_append,List.length_singleton] at len
  have tree : ∃ root, Tree24Model root xs n o := by
    have sh := rep.shape
    generalize builder.reg 0 = p at sh
    cases sh with
    | empty => simp at len
    | live model => exact ⟨_,model⟩
  obtain ⟨root,model⟩ := tree
  refine ⟨⟨⟨_,_,model⟩,lab,?_,co.lane,co.sorted,co.edges⟩,?_,?_⟩
  · intro i mi m
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact rep.disj _ mi (Finmap.mem_of_lookup_eq_some (inc _ _ lk))
  · simp +decide [Leads,init,full,rep.left,rep.right,Splitter.firstPtr,Splitter.lastPtr,Exact.leaf,
      List.head?_eq_getElem?,List.getLast?_eq_getElem?,len]
  rw [←len]
  exact model.card_le

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
