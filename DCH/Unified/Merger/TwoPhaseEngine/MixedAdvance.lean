module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedRecord
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {s : State} {x : Data} {h base : Heap} {items : List (Item S T H)}
  {prior : List Event} {loc : Point → Loc} {item : Item S T H}

theorem Input.advance (pre : Input x d τ h base s (item::items) prior)
    (data : ScanData x (!d) τ h S T H loc) (access : Contact.AccessPath x (!(!d)) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!(!d)))
    (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H)) (a b : Contact.Bank) (old : Word) :
    ∃ t a' b' w frame ys fresh tested picked k,
      (body d).Runs (load s a b old) (load t a' b' w) k (s.size + item.extra) ∧
      Input x d τ h frame t items (fresh ++ prior) ∧
      Record h τ W base frame s t prior item ys fresh tested picked k := by
  have cur : s.reg (port 0) = .ptr item.site.addr := pre.head
  have rows : Worklist s.heap (item.site :: sites items) := pre.work
  have live : Region s.heap base (item.site.ids ++ (sites items).flatMap SiteData.ids) := pre.region
  obtain ⟨⟨_,_,_,_,_,_,rd,_⟩,_⟩ := id rows
  have start := bank_runs a b old (check_runs d cur rd)
  have ptr := (checked.head d s item.site).trans cur
  have zero := (checked.saved d s item.site (arg 9) (by decide) (by decide)).trans pre.zero
  have hd := (checked.saved d s item.site (Emit.source 3) (by decide) (by decide)).trans pre.events
  have ready := pre.ready item List.mem_cons_self
  cases item with
  | previous z =>
    obtain ⟨pol,left,right⟩ := ready
    obtain ⟨t,run,_,pos,tail,hit,bank',same,_,pushed⟩ := reuse_raw ptr zero rows live
    have branch := ifEq_true (Q:=runCell) ((checked.test d s z a b old left right).mpr pol)
      (bank_runs a b old run)
    have growth : Region t.heap base (z.ids ++ (sites items).flatMap SiteData.ids) := by
      have reg := live
      have ne (i) (m : i ∈ base) : i ≠ z.addr := fun eq =>
        live.free z.addr (List.mem_append_left _ (by simp [Item.site,site_parts])) (eq ▸ m)
      apply reg.update
      · ext i
        by_cases eq : i = z.addr
        · subst i
          rw [Finmap.mem_keys,Finmap.mem_keys]
          exact iff_of_true hit (Finmap.mem_of_lookup_eq_some rd)
        rw [Finmap.mem_keys,Finmap.mem_keys,Finmap.mem_iff,Finmap.mem_iff,same _ eq]
        rfl
      exact fun i m => same _ (ne _ m)
    obtain ⟨frame,rest,grow⟩ := growth.move.partition
    refine ⟨t,a,b,old,frame,[],[],0,0,86,?_,pre.tail rest grow.keep (pre.log.mono grow.keep)
      tail pos ?_ ?_ ?_,.reverse grow ?_⟩
    · exact (Routine.seq_runs _ start branch).mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl))
    · rw [bank',Function.update_of_ne (by decide : arg 9 ≠ arg 3)];exact zero
    · rw [bank',Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3)];exact hd
    · intro i m
      exact same _ fun eq => (List.nodup_append.mp live.unique).2.2 _
        (by simp [Item.site,site_parts] : z.addr ∈ (Item.previous (S:=S) (T:=T) (H:=H) z).site.ids) _ m eq.symm
    simp only [Item.site] at pushed
    rw [checked.saved d s z (arg 3) (by decide) (by decide)] at pushed
    exact pushed
  | stationary j m =>
    obtain ⟨pol,left,right,room,prep,res,cur'⟩ := ready
    obtain ⟨out,ys,fresh,rs,entries,k,batch,rest,phy,run,_,pos,nil,work,link,lg,reportsClean,
      reports,cols,num,parked,events,len,starts,pay,part,sites',size,ext,kept,valid⟩ :=
      cell_of_routes (s:=checked d s j.z) (W:=W) data access exactRows live rows ptr zero pre.log hd room
        (Item.space live) pre.inc prep res cur' search a b old
    obtain ⟨t,a',b',w,rfl⟩ := unpack out
    obtain ⟨frame,rem,grow,log⟩ := remainder (t:=t) pre.log lg part sites' ext (fun e m => (valid e m).1)
    have ne : j.z.polarity ≠ d := by rw [pol];simp
    have branch := ifEq_false (P:=bank reuseRoutine)
      (mt (checked.test d s j.z a b old left right).mp ne) run
    refine ⟨t,a',b',w,frame,ys,fresh,_,_,k+63,?_,pre.tail rem grow.keep log work ?_ ?_ ?_ kept,
      .scan reports cols num reportsClean parked events len starts pay part sites' size ?_ grow⟩
    · exact (Routine.seq_runs _ start branch).mono (by omega)
        (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl))
    · exact (get t a' b' w _).symm.trans pos
    · exact (get t a' b' w _).symm.trans nil
    · exact (get t a' b' w _).symm.trans link
    intro ev m
    obtain ⟨ptr,sep,read⟩ := valid _ m
    refine ⟨ptr,sep,read.move ?_⟩
    have hit : ev.query.sep ∈ frame := (grow.domain _).mpr (.inl
      (List.mem_append_right _ (List.mem_map_of_mem m)))
    have key := (ext.domain ev.query.sep).mpr (.inl (List.mem_append_left _ (List.mem_map_of_mem m)))
    obtain ⟨_,rd'⟩ := Finmap.mem_iff.mp key
    exact (projected rem _ hit).trans (((swapSplit part).read (sites'.keep _ _ rd')).trans rd'.symm)

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
