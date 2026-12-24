module

public import DCH.Merger.Machine.BridgeReplacementBudget

/-! Public predecessor fields written by the actual finite, ray and gap
bridge calls. An inactive call only updates its own certificate records.
The search history records each public write in instruction order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Capture CrossingRoute Retarget RayScan
open FiniteQueue (Ticket)
open scoped Classical

def landings (jobs : List (Option ExecutedSearch)) := jobs.filterMap (fun job => job.map ExecutedSearch.finish)

def lastPublic (loc : Point→ℕ) (j : ℕ) (v : Option Word) (e : Point×Point) :=
  if loc e.2=j then some (.ptr (loc e.1)) else v

def PublicWrites (h k : Storage) (loc : Point→ℕ) (es : List (Point×Point)) :=
  k.keys=h.keys ∧ ∀j∈h.keys,read k j 5=es.foldl (lastPublic loc j) (read h j 5)

theorem PublicWrites.nil (h : Storage) (loc : Point→ℕ) : PublicWrites h h loc [] := ⟨rfl,fun _ _ => rfl⟩

theorem PublicWrites.then_ {h k t loc xs ys} (a : PublicWrites h k loc xs) (b : PublicWrites k t loc ys) :
    PublicWrites h t loc (xs++ys) := by
  refine ⟨b.1.trans a.1,fun j m => ?_⟩
  rw [List.foldl_append,←a.2 j m];exact b.2 j (a.1 ▸ m)

theorem public_write {h : Storage} {loc : Point→ℕ} {e : Point×Point} (j : ℕ) (m : j∈h.keys) :
    read (setField h (loc e.2) 5 (.ptr (loc e.1))) j 5=lastPublic loc j (read h j 5) e := by
  by_cases id : loc e.2=j
  · rw [id,set_read m];simp [lastPublic,id]
  · exact (outside_write (by tauto)).trans (by simp [lastPublic,id])

private theorem public_frame (h : Storage) (i j : ℕ) (f : Fin 9) (w : Word) (hf : f≠5) :
    read (setField h i f w) j 5=read h j 5 := outside_write (fun bad => hf bad.2.symm)

theorem updated_public_fields {J h k loc room id z e g a b flag rev xs}
    (write : CrossingRoute.Updated J h k loc room id z e g a b flag rev xs) :
    PublicWrites h k loc (if flag then [e] else []) := by
  obtain ⟨_,_,_,_,_,_,_,_,heap⟩ := write.slots
  refine ⟨write.frame.1,fun j m => ?_⟩
  rw [heap]
  cases flag
  · simp (disch := decide) only [Bool.false_eq_true,ite_false,labelHeap,Data.reface,public_frame,List.foldl_nil]
  · simp (disch := decide) only [ite_true,labelHeap,Data.paint,public_frame,List.foldl_cons,List.foldl_nil]
    exact public_write j m

theorem History.public_fields {W J h k qs jobs} (run : History W J h k qs jobs) :
    PublicWrites h k W.loc (landings jobs) := by
  induction run with
  | nil => exact .nil ..
  | @cons h k t q job qs os active write search rest ih =>
    have step := updated_public_fields write
    cases job with
    | none => exact step.then_ ih
    | some w =>
      have finish := (search w rfl).2.2
      simpa only [landings,List.filterMap_cons,Option.map_some,Option.isSome_some,ite_true,List.cons_append,List.nil_append,finish] using step.then_ ih

theorem ray_public_fields {W I J p now h k is jobs} (run : RayScan.Results W I J p now h k is jobs) :
    PublicWrites h k W.loc (landings jobs) := by
  induction run with
  | nil => exact .nil ..
  | @cons h k t i job is os result rest ih =>
    cases sel : scheduledRow I J p i now with
    | none =>
      rw [RayScan.Result,sel] at result
      obtain ⟨rfl,rfl⟩ := result;exact ih
    | some z =>
      rw [RayScan.Result,sel] at result
      obtain ⟨_,_,_,_,_,_,_,write,moves⟩ := result
      have step := updated_public_fields write
      cases job with
      | none => exact step.then_ ih
      | some w =>
        have finish := (moves w rfl).2.2
        simpa only [landings,List.filterMap_cons,Option.map_some,Option.isSome_some,ite_true,List.cons_append,List.nil_append,finish] using step.then_ ih

theorem gap_public_fields {W I J post h k job} (run : GapResult W I J post h k job) :
    PublicWrites h k W.loc (landings [job]) := by
  refine ⟨(gap_frame run).1,fun j m => ?_⟩
  by_cases any : ∃e,gapPartner J e
  · obtain ⟨e,ge⟩ := any
    obtain ⟨_,g,a,b,_,_,_,result⟩ := run.2.2 e ge
    cases job with
    | none =>
      split at result
      · obtain ⟨_,_,_,_,_,_,_,_,heap⟩ := result.slots
        rw [heap];simp (disch := decide) only [Option.isSome_none,Bool.false_eq_true,ite_false,Data.reface,public_frame];rfl
      · rw [result.1];rfl
    | some w =>
      simp only [Option.isSome_some,true_or,ite_true] at result
      obtain ⟨_,_,_,_,_,_,_,_,heap⟩ := result.slots
      have same := gap_partner_unique (run.1 w rfl).1 ge
      rw [heap];simp (disch := decide) only [ite_true,Data.paint,public_frame]
      change _=lastPublic W.loc j _ w.finish
      rw [same];exact public_write j m
  · obtain ⟨rfl,rfl⟩ := run.2.1 (not_exists.mp any);rfl

theorem actual_public_writes {W I J p post old h₁ h₂ h₃ qs fs rs now gap}
    (fin : History W J old h₁ qs fs) (rays : RayScan.Results W I J p now h₁ h₂ allRays rs)
    (last : GapResult W I J post h₂ h₃ gap) : PublicWrites old h₃ W.loc (landings (fs++rs++[gap])) := by
  simpa only [landings,List.filterMap_append] using (fin.public_fields.then_ (ray_public_fields rays)).then_ (gap_public_fields last)

theorem edits_public_fields (h : Storage) (loc : Point→ℕ) (es : List (Point×Point)) :
    PublicWrites h (applyEdits h (incomingWrites loc es)) loc es := by
  induction es generalizing h with
  | nil => exact .nil ..
  | cons e es ih =>
    let k := setField h (loc e.2) 5 (.ptr (loc e.1))
    have step : PublicWrites h k loc [e] := ⟨set_keys ..,fun j m => public_write j m⟩
    exact step.then_ (ih k)

end DCH.Merger.Physical.BridgeCode.RepairBatch
