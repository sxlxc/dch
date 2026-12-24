module

public import DCH.Merger.Machine.BridgeBatchPublicWrites

/-! Exact coverage of the incoming-edge writes. Each finite request and
each one of the four ray slots feeds its actual guarded dispatch, including
inactive retargets. The last optional landing belongs to the unique gap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay RayScan
open FiniteQueue (Ticket)
open scoped Classical

private theorem one_landing (job : Option ExecutedSearch) (act : Prop) {e : Point×Point}
    (test : job.isSome ↔ act) (finish : ∀w∈job,w.finish=e) (z : Point×Point) :
    z∈landings [job] ↔ act ∧ z=e := by
  cases job with
  | none => simp [landings,show ¬act from fun h => Bool.noConfusion (test.mpr h)]
  | some w => simp [landings,finish w rfl,test.mp rfl]

theorem History.landings_iff {W J h k qs jobs} (run : History W J h k qs jobs) (e : Point×Point) :
    e∈landings jobs ↔ ∃q∈qs,activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) q.tagged ∧ e=RequestQueue.partner J q.tagged := by
  induction run with
  | nil => simp [landings]
  | @cons h k t q job qs os active write search rest ih =>
    have first_ := one_landing job _ active (fun w m => (search w m).2.2) e
    have shape : landings (job::os)=landings [job]++landings os := List.filterMap_append (l:=[job]) (l':=os)
    rw [shape,List.mem_append,first_,ih,List.exists_mem_cons_iff]

theorem ray_landings_iff {W I J p now h k is jobs} (run : Results W I J p now h k is jobs) (e : Point×Point) :
    e∈landings jobs ↔ ∃i∈is,∃z∈scheduledRow I J p i now,
      activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) (directed i.2 z) ∧ e=RequestQueue.partner J (directed i.2 z) := by
  induction run with
  | nil => simp [landings]
  | @cons h k t i job is os result rest ih =>
    have shape : landings (job::os)=landings [job]++landings os := List.filterMap_append (l:=[job]) (l':=os)
    rw [shape,List.mem_append,ih,List.exists_mem_cons_iff]
    apply or_congr_left
    cases sel : scheduledRow I J p i now with
    | none =>
      rw [RayScan.Result,sel] at result;rw [result.2];simp [landings]
    | some z =>
      rw [RayScan.Result,sel] at result
      obtain ⟨_,_,_,_,_,_,active,_,moves⟩ := result
      simpa using one_landing job _ active (fun w m => (moves w m).2.2) e

theorem gap_landings_iff {W I J post h k job} (run : GapResult W I J post h k job) (e : Point×Point) :
    e∈landings [job] ↔ gapPartner J e ∧ Needed I J post e := by
  by_cases g : gapPartner J e
  · have one := one_landing job _ (run.2.2 e g).1 (fun w m => gap_partner_unique (run.1 w m).1 g) e
    simpa [g] using one
  · cases job with
    | none => simp [landings,g]
    | some w => have ne : w.finish≠e := fun eq => g (eq ▸ (run.1 w rfl).1)
                simp [landings,Ne.symm ne,g]

theorem ray_rows_cover {J now} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J) (current : Correct J now)
    {z : Tagged} (mem : z∈J.eventSet) (ray : z.tag≠.finite) :
    ∃i∈allRays,∃r∈now i,directed i.2 r=z := by
  let g := decide (z.tag=.leftRay)
  let dummy : RayRow := ⟨0,z.point⟩
  have eq : directed g dummy=z := by obtain ⟨point,tag⟩ := z;cases tag <;> first | contradiction | rfl
  obtain ⟨side,hit⟩ := (issued_iff ok gp ex g dummy).mp (eq ▸ mem)
  have seen := (current (side,g)).trans hit
  obtain ⟨r,hr,same⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨(side,g),by cases side <;> cases g <;> decide,r,hr,same.trans eq⟩

theorem batch_coverage {W I d p L pre post old h₁ h₂ h₃ qs fs rs now gap} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points) (ex : exclusive I) (dis : exclusive (I.replace d p L))
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (fin : History W (I.replace d p L) old h₁ qs fs) (rays : Results W I (I.replace d p L) p now h₁ h₂ allRays rs)
    (last : GapResult W I (I.replace d p L) post h₂ h₃ gap) (current : Correct (I.replace d p L) now)
    (allowed : ∀q∈qs,q.tagged∈requests I (I.replace d p L) p)
    (complete : ∀z∈requests I (I.replace d p L) p,z.tag=.finite → ∃q∈qs,q.tagged=z) (e : Point×Point) :
    e∈landings (fs++rs++[gap]) ↔ Needed I (I.replace d p L) post e := by
  let J := I.replace d p L
  have shape : landings (fs++rs++[gap])=landings fs++landings rs++landings [gap] := by simp only [landings,List.filterMap_append]
  rw [shape,List.mem_append,List.mem_append,fin.landings_iff,ray_landings_iff rays,gap_landings_iff last,lg,rg]
  have known {z} (req : z∈requests I J p) := RequestQueue.partner_spec legal.result gp dis (requested_current req)
  constructor
  · rintro ((⟨q,m,a,rfl⟩|⟨i,_,z,sel,a,rfl⟩)|⟨_,need⟩)
    · exact GapBinding.needed_of_active legal gone cut (known (allowed q m)) a
    · exact GapBinding.needed_of_active legal gone cut (known (of_decide_eq_true (Option.filter_eq_some_iff.mp sel).2)) a
    · exact need
  · intro need
    have mk (side : Bool) (gap : Gap (J.side side).toFinset (J.side (!side)).toFinset e) : gapPartner J e :=
      ⟨need.2.1,needed_mixed dis need,side,gap⟩
    rcases scheduled_coverage ok legal gone cut oldGP gp ex dis need with ⟨z,req,ass⟩|g|g
    · have active := (activeTag_iff legal gone cut ass).mpr need.1
      have canonical := known req
      have id : e=RequestQueue.partner J z := event_edge_unique upperVertex_x_injective ass.1 canonical.1 z.tag ass.2.1 canonical.2.1
      by_cases finite : z.tag=.finite
      · obtain ⟨q,m,rfl⟩ := complete z req finite
        exact .inl (.inl ⟨q,m,active,id⟩)
      · obtain ⟨i,mi,r,hr,rz⟩ := ray_rows_cover legal.result gp dis current (requested_current req) finite
        exact .inl (.inr ⟨i,mi,r,Option.filter_eq_some_iff.mpr ⟨hr,by simpa only [rz,decide_eq_true_eq] using req⟩,rz ▸ active,rz ▸ id⟩)
    · exact .inr ⟨mk false g,need⟩
    · exact .inr ⟨mk true g,need⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch
