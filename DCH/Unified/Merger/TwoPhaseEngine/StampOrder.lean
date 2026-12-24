module
public import DCH.Unified.Merger.TwoPhaseEngine.Stamp
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {pre out o h g ext f : Heap} {ids : List ℕ} {zs : List SiteData} {data : Data}
  {l r : Word}

theorem Stamped.frame (log : Stamped pre out ids l r) (sp : Split pre h f)
    (inside : ∀ i ∈ ids, i ∈ h) :
    ∃ k, Split out k f ∧ Stamped h k ids l r := by
  have sub : CertRefine.Seed.Contains f out := by
    intro i row rd
    exact (log.away i (fun m => sp.sep i (inside i m) (Finmap.mem_of_lookup_eq_some rd))).trans
      ((swapSplit sp).read rd)
  obtain ⟨k,sep,off⟩ := DisjointCoreFront.separate sub
  have keys : k.keys = h.keys := by
    ext i
    have eq := Finset.ext_iff.mp log.keys i
    rw [sp.eq,sep.eq] at eq
    simp only [Finmap.mem_keys,Finmap.mem_union] at eq ⊢
    have a := sp.sep i
    have b := sep.sep i
    tauto
  have old (i : ℕ) (n : i ∉ f) : h.lookup i = pre.lookup i := by
    rw [sp.eq,JoinDelete.rows_union_comm sp.sep,Finmap.lookup_union_right n]
  refine ⟨k,swapSplit sep,keys,?_,?_⟩
  · intro i outside
    by_cases mem : i ∈ f
    · rw [Finmap.lookup_eq_none.mpr (sep.sep _ mem),
        Finmap.lookup_eq_none.mpr (fun m => sp.sep _ m mem)]
    rw [off i (by rwa [Finmap.mem_keys]),old i mem,log.away i outside]
  intro i m
  have n := sp.sep i (inside i m)
  rw [off i (by rwa [Finmap.mem_keys]),old i n]
  exact log.rows i m

/-- The padded search tree and the caller's exterior keep their original
heaps. Only the open headers inside the owned core are rewritten. -/
theorem Stamped.reassemble (log : Stamped pre out (zs.map SiteData.addr) l r)
    (sp : Split pre o h) (part : Split h g (ext ∪ f))
    (keys : g.keys = (zs.flatMap SiteData.ids).toFinset)
    (pins : SpineFront.SurvivingCutPins data ext) (work : Worklist pre zs) :
    ∃ rest core, Split out o rest ∧ Split rest core (ext ∪ f) ∧ core.keys = g.keys ∧
      Stamped h rest (zs.map SiteData.addr) l r ∧ Stamped g core (zs.map SiteData.addr) l r ∧
      SpineFront.SurvivingCutPins data out ∧ Worklist out zs := by
  have inside (i : ℕ) (m : i ∈ zs.map SiteData.addr) : i ∈ g := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rw [←Finmap.mem_keys,keys,List.mem_toFinset]
    exact List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩
  obtain ⟨rest,sep,one⟩ := log.frame (swapSplit sp) (by
    intro i m
    rw [part.eq,Finmap.mem_union]
    exact .inl (inside i m))
  obtain ⟨core,sub,two⟩ := one.frame part inside
  have inc : CertRefine.Seed.Contains ext out := by
    intro i row rd
    apply sep.read
    apply (swapSplit sub).read
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)]
    exact rd
  refine ⟨rest,core,swapSplit sep,sub,two.keys,one,two,?_,log.worklist work⟩
  intro d c mc
  obtain ⟨⟨p,q⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := pins d c mc
  exact ⟨⟨inc _ _ p,inc _ _ q⟩,a,b,br,⟨u,v,inc _ _ lu,inc _ _ lv,ua,vb⟩,
    row,inc _ _ lk,fields⟩

variable {n : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {τ : Params} {scan : StageSource n I J K G b flip p xs f}
  {e : Stage2Input τ scan} {v : Opening.Mem} {y z : State} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {q : ℕ}

open ColumnRay

/-- The actual ordered opening supplies all the ownership and size facts.
The six-register pass reads the head from the saved opening bank. -/
theorem OpenOrder.stamp_runs (order : OpenOrder e.toEngineInput v y hist m gone)
    (sp : Split z.heap o y.heap) (pad : Padded z scan.patch.rows q o)
    {s : Store 6 10} (heap : s.heap = z.heap) (head : s.reg 0 = (low y).reg 1)
    (left : s.reg 1 = l) (right : s.reg 2 = r) :
    let ids := (hist.map Prod.snd).map SiteData.addr
    ∃ u rest core, stamp.Runs s u 171 s.size ∧ Stamped z.heap u.heap ids l r ∧
      Split u.heap o rest ∧ Padded {z with heap := u.heap} scan.patch.rows q o ∧
      Split rest core (e.ext ∪ f) ∧ core.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset ∧
      SpineFront.SurvivingCutPins scan.data u.heap ∧ Worklist u.heap (hist.map Prod.snd) ∧
      ∀ site ∈ stream false hist, field u.heap site.addr 7 = l ∧ field u.heap site.addr 8 = r := by
  intro ids
  obtain ⟨g,part,keys,_⟩ := order.frame
  rw [e.caller.eq] at part
  have work := Fusion.Worklist_mono order.work (included sp.eq sp.sep)
  have nd : ids.Nodup := by
    unfold ids
    rw [order.ids]
    exact e.toSlab.distinct
  have size : (hist.map Prod.snd).length ≤ 24 := by
    rw [List.length_map,←order.aligned.length_eq,e.aligned.length_eq]
    exact e.small
  have ptr : s.reg 0 = front ids := by rw [head,order.head,←order.ids]
  obtain ⟨u,run,log,_⟩ := TwoPhaseEngine.stamp_runs ptr left right
    (show Worklist s.heap (hist.map Prod.snd) from heap.symm ▸ work) nd size
  rw [heap] at log
  obtain ⟨rest,core,pad',core',same,_,_,pins,rows⟩ :=
    log.reassemble sp part keys e.pins work
  refine ⟨u,rest,core,run,log,pad',pad,core',same.trans keys,pins,rows,?_⟩
  intro site mem
  exact log.fields _ (List.mem_map_of_mem ((collect hist).symm.subset (List.mem_append_left _ mem)))

end DCH.Unified.Merger.TwoPhaseEngine
