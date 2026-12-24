module

public import DCH.Merger.Machine.BridgeGapBinding
public import DCH.Merger.Machine.BridgeGapDomains

/-! Full native gap repair from the source headers in API order. Empty
or overlapping domains perform no write. For separated domains the
same entry handles a searched bridge, a new gap on an old bridge, and
an already separated pair of sources. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.GapBinding
open PointerMachine FingerTree.Code SourceSplice Overlay Capture Retarget
open CrossingRoute (Scene)
open scoped Classical

def dispatch (f : Fin 9) : Routine (R+R) F := .seq (low 5) ((orderSources.code 5).bank R) <|
  .seq (low 5) ((detect.code 5).bank R) (.branch (.equal (low 18) (low 5)) (.skip (R+R) F) (separated f))

def fixedTime (f : Fin 9) := orderSources.cost+detect.cost+gapProbe.cost+faceGap.cost+6+max recordCost (hasOld.cost+2+refreshTime f)

theorem bound (f : Fin 9) (job : Option ExecutedSearch) :
    orderSources.cost+1+(detect.cost+1+(separatedTime f job+1))≤fixedTime f+gapTime job := by
  cases job <;> simp only [fixedTime,separatedTime,gapTime,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] <;> omega

theorem full_gap {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (scene : Scene (I.replace d p L) s xs root bank loc room) (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 20=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 21=nextAt (bs.map Prod.fst) .nil)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (gl : s.reg 1=word lo) (gh : s.reg 3=word hi) (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c) (extra : Reg→Word) :
    let J := I.replace d p L
    ∃ (t : Wide) (job : Option ExecutedSearch),(dispatch f).Runs (s.extend extra) t (fixedTime f+gapTime job) s.size ∧
      (∀ w∈job,gapPartner J w.finish ∧ Launched J bank w ∧ Needed I J post w.finish ∧ read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1))) ∧
      ((∀ e,¬gapPartner J e) → t.heap=s.heap ∧ job=none) ∧
      ∀ e,gapPartner J e → (job.isSome ↔ Needed I J post e) ∧
        ∃ g a b,(xs g).getLast?=some a ∧ (xs (!g)).head?=some b ∧ a.point.1<b.point.1 ∧
        (if job.isSome ∨ fs++bs≠[] then Updated J s.heap t.heap loc room e g a b job.isSome (xs g) (xs (!g)) else t.heap=s.heap ∧ gapPartner I e) := by
  let J := I.replace d p L
  let g := flipFor (xs false) (xs true)
  obtain ⟨u,orient,ports,u20,u21⟩ := order_sources_held (scene.sources false) (scene.sources true) (scene.headers false) (scene.headers true) nil_
  have lf : routed g false=g := by cases g <;> rfl
  have rf : routed g true=(!g) := by cases g <;> rfl
  have left : u.reg 16=.ptr (root g) := by simpa only [lf,show header false=(16:Reg) from rfl] using (ports.sources false).trans (scene.headers (routed g false))
  have right : u.reg 17=.ptr (root (!g)) := by simpa only [rf,show header true=(17:Reg) from rfl] using (ports.sources true).trans (scene.headers (routed g true))
  have n := (ports.publicRegs 5 (by decide)).trans nil_
  obtain ⟨v,detect_,heap,flag,hold⟩ := detect_run (ports.heap ▸ scene.sources g) (ports.heap ▸ scene.sources (!g)) left right n
  have first_ := (orderSources.code 5).bank_runs extra (Script.sound _ 5 orient).1
  have second_ := (detect.code 5).bank_runs extra (Script.sound _ 5 detect_).1
  have h : v.heap=s.heap := heap.trans ports.heap
  have us : u.size=s.size := congrArg (fun h => h.keys.card) ports.heap
  have vs : v.size=s.size := congrArg (fun h => h.keys.card) h
  have extSize : (v.extend extra).size=s.size := vs
  have nv := (hold 5 (by decide)).trans n
  by_cases yes : domain (xs g) (xs (!g))
  · obtain ⟨a,ea,b,eb,split⟩ := yes
    obtain ⟨before,cutA⟩ := List.getLast?_eq_some_iff.mp ea
    obtain ⟨after_,cutB⟩ := List.head?_eq_some_iff.mp eb
    have runTag : (Comparison.equal (low 18) (low 5)).target (v.extend extra)=some false := by
      change (Comparison.equal 18 5).target v=some false
      simp [Comparison.target,nv,flag.mpr ⟨a,ea,b,eb,split⟩]
    have banks (j : Bool) : SavedRows v j (xs (routed g j)) (bank (routed g j)) := let b := scene.saved (routed g j)
      ⟨b.fits,b.live,b.sep,fun f => h ▸ b.rows f,fun f => (hold _ (by cases j <;> cases f <;> decide)).trans ((ports.bypasses j f).trans (b.heads f))⟩
    obtain ⟨t,job,e,gap,call,active,updated,launch⟩ := separated_run ok legal gone cut oldGP newGP dis newDis v g bank
      (cutA ▸ h ▸ scene.sources g) (cutB ▸ h ▸ scene.sources (!g)) (cutA ▸ scene.points g) (cutB ▸ scene.points (!g)) split lo hi lg rg
      ((hold 1 (by decide)).trans ((ports.publicRegs 1 (by decide)).trans gl)) ((hold 3 (by decide)).trans ((ports.publicRegs 3 (by decide)).trans gh))
      nv ((hold 19 (by decide)).trans ((ports.publicRegs 19 (by decide)).trans zero))
      ((hold 16 (by decide)).trans left) ((hold 17 (by decide)).trans right) (h ▸ lv) (h ▸ rv)
      (by simpa only [lf,cutA] using banks false) (by simpa only [rf,cutB] using banks true)
      loc room (h ▸ old) cell (h ▸ public_) fs bs f (h ▸ rows) ((hold 20 (by decide)).trans (u20.trans fw)) ((hold 21 (by decide)).trans (u21.trans bw))
      (cutA ▸ h ▸ scene.back g) (cutB ▸ h ▸ scene.back (!g)) (cutB ▸ h ▸ scene.alive (!g))
      (cutA ▸ h ▸ scene.slots g) (cutB ▸ h ▸ scene.slots (!g)) (cutA ▸ cutB ▸ scene.apart g) extra
    have run := Routine.seq_runs (low 5) first_ (Routine.seq_runs (low 5) second_ (Routine.branch_runs (P:=Routine.skip (R+R) F) (Q:=separated f) runTag call))
    refine ⟨t,job,run.mono (bound f job) (by simp [us,vs,extSize]),?_,fun no => (no e gap).elim,?_⟩
    · intro w m
      obtain ⟨orig,eq,link⟩ := launch w m
      have some_ : job.isSome := (Option.isSome_iff_exists.mpr ⟨w,m⟩)
      rw [eq];exact ⟨gap,orig,active.mp some_,link⟩
    · intro q m
      obtain rfl := gap_partner_unique m gap
      rw [h] at updated
      exact ⟨active,g,a,b,ea,eb,split,by simpa only [cutA,cutB] using updated⟩
  · have stop : (Comparison.equal (low 18) (low 5)).target (v.extend extra)=some true := by
      change (Comparison.equal 18 5).target v=some true
      simp [Comparison.target,nv,not_not.mp (flag.not.mpr yes)]
    have no (e : Point×Point) (m : gapPartner J e) : False := by
      obtain ⟨rev,gap⟩ := m.2.2
      have orient : g=rev := flip_correct xs scene.points rev gap
      exact yes (orient ▸ source_gap_of_gap xs scene.points rev gap)
    have run := Routine.seq_runs (low 5) first_ (Routine.seq_runs (low 5) second_
      (Routine.branch_runs (P:=Routine.skip (R+R) F) (Q:=separated f) stop (Routine.skip_runs (v.extend extra))))
    exact ⟨v.extend extra,none,run.mono (by simp only [fixedTime,gapTime,Option.map_none,Option.getD_none];omega)
      (by simp [us,extSize]),by simp,fun _ => ⟨h,rfl⟩,fun e m => (no e m).elim⟩

end DCH.Merger.Physical.BridgeCode.GapBinding
