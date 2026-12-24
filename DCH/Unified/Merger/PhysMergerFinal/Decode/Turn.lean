module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Combine
import Mathlib.Tactic

/-! The code tests field six and then field two. A leaf keeps its site
payload whether it came from a prior reverse fragment or a paused turn. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}
open DCH.Unified.JoinDelete

variable {o u : Signal} {as₀ bs₀ cs₀ : List Signal} {cs : List (List Signal)}
  {l r w : Word} {i₀ i₁ i₂ : Fin R_tp}
variable {i₃ i₄ : Fin R_tp}

variable {cs' : List (List Signal)}

theorem leaf_reduce
    (stack : Stacked s.heap cs) (nd : (names (o::cs.flatten)).Nodup)
    (top : s.reg highHead = stackTop cs)
    (zero' : s.reg zero = .nil) (ptr : s.reg cur = .ptr o.addr)
    (rd : s.heap.lookup o.addr = some (o.row p)) (live : o.row p 6 ≠ .nil)
    (ok : step o cs = some cs') :
    Reduced (.seq leaf (roll cur)) s o cs cs' := by
  obtain ⟨g,go,post,edit⟩ := leaf_exec rd ptr zero' top
  have out : cs' = [o]::cs ∧ o.spare = none := by
    cases o with
    | prior => exact ⟨(Option.some.inj ok).symm,rfl⟩
    | turn op =>
      cases op with
      | pause => exact ⟨(Option.some.inj ok).symm,rfl⟩
      | select | invert => exact (live rfl).elim
  rw [out.1]
  exact Reduced.finish (ys:=[]) go post stack ptr edit.away (by simp [edit.keys,out.2]) nd rfl

theorem turn_exec (stack : Stacked s.heap cs) (nd : (names (o::cs.flatten)).Nodup)
    (top : s.reg highHead = stackTop cs)
    (zero' : s.reg zero = .nil) (ptr : s.reg cur = .ptr o.addr)
    (rd : s.heap.lookup o.addr = some (o.row p)) (ok : step o cs = some cs') :
    ∃ t, turn.exec s = some t ∧ Stacked t.heap cs' ∧ t.reg highHead = stackTop cs' ∧
      saved t = Function.update (saved s) (arg 3) p ∧
      Away s.heap t.heap (o :: cs.flatten) ∧ t.heap.keys = s.heap.keys \ o.spare.toList.toFinset := by
  obtain ⟨u,head,hp,bank,high,after_,flag',kind'⟩ := header_exec ptr rd
  have nil : u.reg zero = .nil := (congrFun bank (arg 9)).trans zero'
  have at_ : u.reg cur = .ptr o.addr := (congrFun bank (arg 3)).trans ptr
  rw [←hp] at stack rd
  suffices Reduced (.ifEq flag zero binary (.seq leaf (roll cur))) u o cs cs' by
    obtain ⟨t,run,done,tip,regs,away,keys⟩ := this
    exact ⟨_,seq_exec head run,done,tip,by rw [regs,bank,after_],by rwa [hp] at away,
      by rwa [hp] at keys⟩
  by_cases n : o.row p 6 = .nil
  · have short : ∃ a b l, cs = a :: b :: l := by
      cases cs with
      | nil =>
        cases o with
        | prior => contradiction
        | turn op => cases op <;> contradiction
      | cons a cs =>
        cases cs with
        | nil =>
          cases o with
          | prior => contradiction
          | turn op => cases op <;> contradiction
        | cons => exact ⟨_,_,_,rfl⟩
    obtain ⟨a,b,rest,rfl⟩ := short
    have go := binary_exec stack nd (high.trans top) nil at_ rd n kind' ok
    unfold Reduced
    simp only [Step.exec,flag',n,nil,ite_true]
    exact go
  have run := leaf_reduce stack nd (high.trans top) nil at_ rd n ok
  unfold Reduced
  simp only [Step.exec,flag',nil,ite_eq_right n]
  exact run

def keep (o : Signal) := o.spare.isNone

theorem reduction (ok : step o cs = some cs') :
    cs'.flatten.Perm (([o].filter keep) ++ cs.flatten) := by
  cases o with
  | prior => cases Option.some.inj ok;exact .refl _
  | turn op =>
    cases op with
    | pause => cases Option.some.inj ok;exact .refl _
    | select =>
      rcases cs with _|⟨a,_|⟨b,cs⟩⟩ <;> try contradiction
      cases Option.some.inj ok
      simp [keep,Signal.spare,Op.spare]
    | invert d =>
      rcases cs with _|⟨a,_|⟨b,cs⟩⟩ <;> try contradiction
      cases Option.some.inj ok
      rw [List.flatten_cons,List.flatten_cons,List.flatten_cons,←List.append_assoc a b]
      change ((b ++ .turn (.invert d)::a) ++ cs.flatten).Perm ((.turn (.invert d)::(a ++ b)) ++ cs.flatten)
      exact (List.perm_append_comm.trans (List.Perm.refl _)).append_right _


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
