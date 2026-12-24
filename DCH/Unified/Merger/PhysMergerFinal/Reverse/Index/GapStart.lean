module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedShoot
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedSetupBase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical

/-- First look at the owner of the raw successor. If it is covered, the
pivot is in the span of that cut even if the two guards are far apart. -/
def readOwner : Step R_tp 10 := .seq
  (.read (port 19) 1 (port 25)) (.read (port 25) 7 (port 25))

def startGuarded (back : Bool) : Machine :=
  .seq (port 27) (readOwner.toRoutine (port 27))
    (ifEq (port 25) (port 31) (startClipped back)
      (.seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back)))

def ClearGap (lane : List Loc) (τ : Params) (l r : Loc) :=
  l.shortcut = none ∧ r.shortcut = none ∧ (l.eval τ).1 < (r.eval τ).1 ∧
    ∀ z ∈ lane, z.shortcut = none → (l.eval τ).1 < (z.eval τ).1 → (r.eval τ).1 ≤ (z.eval τ).1

theorem ClearGap.of_adj {T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool}
    {f : Heap} {τ : Params} {v : ColumnRay.Window} (surf : ClippedSurface x sd f τ T H)
    (wings : Refine.Wings (x.lane sd) v)
    (edge : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ)) :
    ClearGap (x.lane sd) τ v.l v.r := by
  obtain ⟨mid,eq⟩ := wings
  have ml : v.l ∈ x.lane sd := by simp [eq,ColumnRay.Window.left]
  have mr : v.r ∈ x.lane sd := by simp [eq,ColumnRay.Window.right]
  exact ⟨(surf.clear_iff ml).mp edge.1,(surf.clear_iff mr).mp edge.2.1,edge.2.2.1,
    fun z m h => edge.2.2.2 _ ((surf.clear_iff m).mpr h)⟩

theorem startGuarded_wide {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {s : State} {v : ColumnRay.Window}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ) (p : Setup x sd τ f c j back)
    (ends : Refine.Ends f j.line) (wings : Refine.Wings (x.lane sd) v)
    (edge : ClearGap (x.lane sd) τ v.l v.r)
    (brV : Exact.Bracket τ v c.origin)
    (rr : RayRegs s j) (r19 : s.reg (port 19) = .ptr v.l.addr) (r20 : s.reg (port 20) = .ptr v.r.addr)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (startGuarded back).Runs s t (startFee back+5) s.size ∧ t.heap = s.heap ∧
      saved t = saved s ∧ StartOut x sd back τ c j t := by
  obtain ⟨mid,raw⟩ := wings
  have lane : x.lane sd = v.before ++ v.l :: (mid ++ v.r :: v.after_) := by
    simpa [ColumnRay.Window.left,ColumnRay.Window.right] using raw
  obtain ⟨nxt,rest,eq⟩ : ∃ nxt rest, mid ++ v.r :: v.after_ = nxt :: rest := by
    cases mid with
    | nil => exact ⟨_,_,rfl⟩
    | cons => exact ⟨_,_,rfl⟩
  have pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) v.l nxt :=
    ⟨v.before,rest,by rw [lane,eq]⟩
  have clear := edge.1
  obtain ⟨_,rd,link,_,_,leftMark⟩ := surf.lane.pin.links v.before v.l (nxt::rest) (by rw [lane,eq])
  obtain ⟨pre,post,pos⟩ := List.append_of_mem pair.mem.2
  obtain ⟨_,rn,_,_,_,own⟩ := surf.lane.pin.links pre nxt post pos
  have nd : (x.lane sd).Nodup := by
    have inc := upperChain_increasing T
    rw [←surf.lane.chain.order,List.pairwise_map] at inc
    exact inc.imp (fun lt eq => lt.ne (congrArg (fun v : Loc => (v.eval τ).1) eq))
  have own := own.from_left nd pair clear
  have leftExact : ∀ r, f.lookup v.l.addr = some r → r 7 = JoinDelete.optPtr v.l.shortcut := by
    intro row r
    cases Option.some.inj (r.symm.trans rd)
    exact leftMark.clear clear
  let u := (s.put (port 25) (.ptr nxt.addr)).put (port 25) (JoinDelete.optPtr nxt.shortcut)
  have one : (readOwner.toRoutine (port 27)).Runs s u 3 s.size := by
    change _ = Word.ptr nxt.addr at link
    exact (Step.sound _ _ (by simp [readOwner,Step.exec,Store.put,r19,sub _ _ rd,
      sub _ _ rn,link,own,u])).1
  have same (i : Fin 32) (ne : i ≠ 25) : u.reg (port i) = s.reg (port i) := by
    simp [u,Store.put,Fusion.ports ne]
  have rru : RayRegs u j := ⟨(same _ (by decide)).trans rr.1,
    (same _ (by decide)).trans rr.2.1,(same _ (by decide)).trans rr.2.2.1,
    (same _ (by decide)).trans rr.2.2.2⟩
  have sv : saved u = saved s := by funext i; simp [u, Store.put, Fusion.reg_saved, apart]
  have ptr : u.reg (port 25) = JoinDelete.optPtr nxt.shortcut := by simp [u,Store.put]
  cases hsc : nxt.shortcut with
  | none =>
    have empty : mid = [] := by
      cases mid with
      | nil => rfl
      | cons w ws =>
        obtain ⟨e,h⟩ := List.cons.inj eq
        subst w
        have ord := upperChain_increasing T
        rw [←surf.lane.chain.order,List.pairwise_map,lane,eq] at ord
        have ord' := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
        have lt : (nxt.eval τ).1 < (v.r.eval τ).1 :=
          (List.pairwise_cons.mp ord').1 _ (by rw [←h];simp)
        exact (lt.not_ge (edge.2.2.2 _ pair.mem.2 hsc
          (pair.eval surf.lane.chain.order).2.2.1)).elim
    have full : v.all = x.lane sd := by rw [raw,empty,List.append_nil];rfl
    obtain ⟨t,two,hp,bank,ok⟩ := startClipped_runs surf sg p ends full brV leftExact rru
      ((same _ (by decide)).trans r19) ((same _ (by decide)).trans r20) sub
    have flag : u.reg (port 25) = u.reg (port 31) := by rw [ptr,hsc,rru.2.2.2];rfl
    exact ⟨t,(Routine.seq_runs (port 27) one (ifEq_true flag two)).mono (by omega)
      (max_le le_rfl (max_le le_rfl le_rfl)),hp,bank.trans sv,ok⟩
  | some i =>
    obtain ⟨k,mk,rfl⟩ := surf.lane.pin.owner nxt pair.mem.2 i hsc
    obtain ⟨a,u₁,u₂,b,br,c1,c2,hu₁,hu₂,scope,ha,h12,hb,rowK⟩ := surf.cut_span mk
    have left : v.l = a := cut_guard_eq (back:=false) surf pair clear hsc br scope
    have right : (v.r.eval τ).1 ≤ (b.eval τ).1 :=
      edge.2.2.2 _ br.right br.clearRight
        (by rw [left];exact ha.trans_le (h12.trans hb.le))
    have org : c.origin.1 ∈ Icc (a.eval τ).1 (b.eval τ).1 :=
      ⟨left ▸ brV.left,brV.right.le.trans right⟩
    rw [hsc] at ptr
    obtain ⟨t,two,hp,bank,ok⟩ :=
      startCut_runs surf sg p ends mk br c1 c2 hu₁ hu₂ scope h12 rowK org rru ptr sub
    have flag : u.reg (port 25) ≠ u.reg (port 31) := by rw [ptr,rru.2.2.2];simp [JoinDelete.optPtr]
    exact ⟨t,(Routine.seq_runs (port 27) one (ifEq_false flag two)).mono (by unfold startFee;omega)
      (max_le le_rfl (max_le le_rfl le_rfl)),hp,bank.trans sv,ok⟩

theorem startGuarded_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {s : State} {v : ColumnRay.Window}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ) (p : Setup x sd τ f c j back)
    (ends : Refine.Ends f j.line) (wings : Refine.Wings (x.lane sd) v)
    (edge : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ))
    (brV : Exact.Bracket τ v c.origin)
    (rr : RayRegs s j) (r19 : s.reg (port 19) = .ptr v.l.addr) (r20 : s.reg (port 20) = .ptr v.r.addr)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (startGuarded back).Runs s t (startFee back+5) s.size ∧ t.heap = s.heap ∧
      saved t = saved s ∧ StartOut x sd back τ c j t :=
  startGuarded_wide surf sg p ends wings (.of_adj surf wings edge) brV rr r19 r20 sub

end DCH.Unified.Merger.TwoPhaseEngine.Wing
