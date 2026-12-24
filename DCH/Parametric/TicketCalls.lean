module

public import DCH.Parametric.Ticket

/-! Physical input packets and output locator lists for the merger-based
line-ticket adapter. Both calls take tagged input streams. The geometric
coordinate-to-ticket function occurs only in their correctness proofs. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket

open Merger Kinetic Cslib.Algorithms.Lean
open scoped Classical

def install (before : Fields) (packet : List (Point × ℕ)) (lines : List Named) : TimeM ℕ Fields :=
  ⟨write before (wire packet lines),4*lines.length+1⟩

structure Output (P : Program) where
  core : CallResult P.machine.State
  fields : Fields
  reported : Option (List Named)
  work : ℕ

def create {P : Program} (left right : List Named) (core : CallResult P.machine.State) : Output P :=
  let a := P.marshal P.blank (left.map Prod.fst)
  let b := P.marshal a.state (right.map Prod.fst)
  let both := (wire a.bases left)++(wire b.bases right)
  let fields := write (fun _ => none) both
  let report := readMany core.state fields core.output
  ⟨core,fields,report.ret,core.time+report.time+10*(left.length+right.length)+4⟩

def replace {P : Program} (before : P.machine.State) (old : Fields) (input : List Named)
    (core : CallResult P.machine.State) : Output P :=
  let packet := P.marshal before (input.map Prod.fst)
  let changed := install old packet.bases input
  let report := readMany core.state changed.ret core.output
  ⟨core,changed.ret,report.ret,core.time+report.time+changed.time+5*input.length+3⟩

theorem named_points (id : Point → ℕ) (xs : List Point) : (named id xs).map Prod.fst=xs := by simp [named,Function.comp_def]

theorem named_len (id : Point → ℕ) (xs : List Point) : (named id xs).length=xs.length := by simp [named]

theorem visible_len (I : Inputs) : I.visible.length ≤ I.left.length+I.right.length := by
  have h := upperChain_increasing I.points
  have distinct := h.imp (fun less eq => less.ne (congrArg Prod.fst eq))
  change (UpperChain I.points).length ≤ _
  rw [←List.toFinset_card_of_nodup distinct]
  have sub : (UpperChain I.points).toFinset ⊆ I.points := fun _ m => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp m))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add I.left.toFinset_card_le I.right.toFinset_card_le))

theorem create_output {P rep φ C} (hs : BaseIdentity P rep φ C) (I : Inputs) (legal : I.Legal)
    (id : Point → ℕ) (left right : List Named) (l : left=named id I.left) (r : right=named id I.right)
    (core : CallResult P.machine.State) (run : P.operations.create I.left I.right core) :
    let out := create (P := P) left right core
    ∃ loc bases, rep core.state I loc bases ∧ Holds out.fields id I bases ∧
      out.reported=some (named id I.visible) ∧ out.work+φ core.state ≤ (C+17)*(1+I.left.length+I.right.length) := by
  subst left; subst right
  let a := P.marshal P.blank I.left
  let b := P.marshal a.state I.right
  obtain ⟨loc,bases,ok,left,right,outs,pay,_⟩ := (hs.create I legal (fun _ => none) (by simp)).2 core run
  let fields := write (fun _ => none) (wire a.bases (named id I.left)++wire b.bases (named id I.right))
  have tags : Holds fields id I bases := init_fields hs ok id a.bases b.bases
    (P.marshal_points ..) (P.marshal_points ..) left right
  obtain ⟨read,work⟩ := read_output hs ok fields id tags I.visible (fun _ m => m)
  have length := visible_len I
  simp only [create,named_points,named_len]
  refine ⟨loc,bases,ok,tags,?_,?_⟩
  · rw [outs]; exact read
  · rw [outs]
    change core.time+(readMany core.state fields _).time+10*(I.left.length+I.right.length)+4+φ core.state ≤ _
    rw [work]
    nlinarith

theorem replace_output {P rep φ C} (hs : BaseIdentity P rep φ C) {s I oldloc bases} (oldRep : rep s I oldloc bases)
    (legal : I.Legal) (d : Bool) (p : Point) (L : List Point) (allow : LegalReplace I d p L)
    (fields : Fields) (id : Point → ℕ) (valid : Holds fields id I bases)
    (input : List Named) (names : input=named id L) (core : CallResult P.machine.State)
    (run : P.operations.replace s d (oldloc.locate p) L core) :
    let out := replace (P := P) s fields input core
    let I' := I.replace d p L
    ∃ loc' newBases, rep core.state I' loc' newBases ∧ Holds out.fields id I' newBases ∧
      out.reported=some (named id (I.report I')) ∧
      (∀ q ∈ I.visible, q ∈ I'.visible → loc'.locate q=oldloc.locate q) ∧
      out.work+φ core.state ≤ φ s+(C+16)*(1+L.length+core.output.length) := by
  subst input
  let I' := I.replace d p L
  let pack := P.marshal s L
  obtain ⟨loc',newBases,ok,moved,stable,_,outs,paid,_⟩ :=
    (hs.replace _ _ _ _ oldRep d p L allow (fun _ => none) (by simp)).2 core run
  let tag := (install fields pack.bases (named id L)).ret
  have tags : Holds tag id I' newBases := next_fields hs legal allow ok id fields valid _ (P.marshal_points ..) moved
  obtain ⟨read,work⟩ := read_output hs ok tag id tags (I.report I') (fun _ mem => (List.mem_filter.mp mem).1)
  have len := congrArg List.length outs
  simp only [List.length_map] at len
  simp only [replace,named_points,named_len]
  refine ⟨loc',newBases,ok,tags,?_,stable,?_⟩
  · rw [outs]; exact read
  · change core.time+(readMany core.state tag core.output).time+(4*(named id L).length+1)+5*L.length+3+
      φ core.state ≤ _
    rw [outs,work,named_len]; rw [←outs]; nlinarith

end DCH.Parametric.Ticket
