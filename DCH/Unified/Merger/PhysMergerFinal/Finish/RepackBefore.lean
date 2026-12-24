module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackSaved
import Mathlib.Tactic

/-! Run the encoding scan on a newly restored overlay, before spacing is established. -/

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

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack

section
variable {base outer core extra : Heap} {tab : IncidentTable}
variable (live : LiveGraph x root base outer tab)
    (ov : SpineOverlay x outer h) (header : h.lookup root = some (headerRow x))
include live ov

include header in
theorem rows : Rows x root h := by
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append,List.mem_append,not_or] at nd
  refine ⟨nd.2.1.1.1.1,nd.1.1.1.1.1,header,?_,fun _ _ m => DisjointCoreFront.lane_side live.graph m⟩
  intro d pre v tail e
  have lt : pre.length < (x.lane d).length := by simp [e]
  have at_ : (x.lane d)[pre.length] = v := by simp [e]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [at_] at lk
  have mv : v ∈ x.all := inAll (b:=d) (by simp [e])
  have rd := Extract.loc_read live ov mv (live.placed.loc v (List.mem_toFinset.mpr mv) _ lk)
  refine ⟨_,rd,?_,rfl⟩
  change DisjointCore.next ((x.lane d).map Loc.addr) pre.length = _
  rw [e,List.map_append,DisjointCore.next,front,List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

theorem previous_row
    (span : x.lane d = pre ++ v::tail) :
    ∃ row, h.lookup v.addr = some row ∧ row 3 = optPtr (pre.map Loc.addr).getLast? := by
  have lt : pre.length < (x.lane d).length := by simp [span]
  have eq : (x.lane d)[pre.length] = v := by simp [span]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have m : v ∈ x.all := inAll (b:=d) (by simp [span])
  refine ⟨_,Extract.loc_read live ov m (live.placed.loc v (List.mem_toFinset.mpr m) _ lk),?_⟩
  change DisjointCore.prev ((x.lane d).map Loc.addr) pre.length = _
  rw [DisjointCore.prev,span,List.map_append]
  simp

include header in
theorem local_before (sp : Split g h f)
    (lane : x.lane d = pre ++ ((l::vs++[r]) ++ tail))
    (mask : Packed D g s.heap) (safe : sound x D)
    (complete : ∀ i, Deep x i → D i ∨ i ∈ (l::vs++[r]).map Loc.addr)
    (left : s.reg 2 = .ptr l.addr) (right : s.reg 10 = .ptr r.addr) :
    ∃ t, localCode.Runs s t (26*vs.length+70) s.size ∧ Compressed x g t.heap ∧ Into s t := by
  have rows := (rows live ov header).frame sp
  have first : x.lane d = pre ++ l::((vs++[r])++tail) := lane
  have last : x.lane d = (pre ++ l::vs) ++ r::tail := by simp [lane]
  obtain ⟨lrow,lk,prev⟩ := previous_row live ov first
  obtain ⟨rrow,rd,following,_⟩ := rows.cell _ _ _ _ last
  have lrd := mask.read (sp.read lk)
  have rrd := mask.read rd
  have lprev : compress D l.addr lrow 3 = optPtr (pre.map Loc.addr).getLast? :=
    (compress_other (by decide)).trans prev
  have rnext : compress D r.addr rrow 1 = front (tail.map Loc.addr) :=
    (compress_other (by decide)).trans following
  obtain ⟨q,good,b⟩ := behind rows first mask safe
  let end_ := front (tail.map Loc.addr)
  let u := ((((s.put 10 end_).put 6 .nil).put 7 (.scalar 1)).put 5 q)
  have ev : setup.exec s = some u := by
    rcases b with ⟨e,rfl⟩|⟨_,row,e,read,key⟩
    · rw [e] at lprev
      simp +decide [setup,Step.seqList,Step.exec,left,right,lrd,rrd,rnext,
        lprev,u,end_,Store.put]
    rw [e] at lprev
    simp +decide [setup,Step.seqList,Step.exec,left,right,lrd,rrd,rnext,
      lprev,u,end_,Store.put,read,key]
  have one := (Step.sound setup 6 ev).1.mono (show setup.cost ≤ 14 by decide)
    (show s.size + setup.allocs ≤ s.size from le_rfl)
  have here : At x u pre ((l::vs++[r])++tail) end_ := by
    simp +decide [u,At,Ready,Store.put,left,good,front,optPtr]
  obtain ⟨_,more,done_,into⟩ := scan_runs rows lane (s:=u) mask safe complete here
  have keeps : Into s u := by simp +decide [u,Into,Store.put]
  exact ⟨_,(Routine.seq_runs 6 one more).mono (by simp;omega) (by simpa using one.output_size),
    done_,into.1.trans keeps.1,into.2.trans keeps.2⟩


end
open DCH.JoinDelete.Physical (Directory)
open SpineBack (Output)
variable {P : Invariant} {E : Directory} {k k' : ℕ} {J : Inputs} {G : Finset Point}
  {flip side : Bool} {z : Point} {L : List Point} {m out : Start.Memory} {u' : Name}
  {job : Start.Work root I J K G u side flip z L h f m out}
  {R : ℕ} (room : R_core ≤ R)

theorem scan_before (entry : Shallow P E root I K u k h job.x z)
    {base outer full extra : Heap} {tab : IncidentTable}
    (live : LiveGraph x root base outer tab) (ov : SpineOverlay x outer full)
    (header : full.lookup root = some (headerRow x)) (mask : Packed D full g)
    (safe : sound x D)
    (data : MaskData job x D) (sp : Split s.heap g extra)
    (left : s.reg 2 = .ptr job.lo.addr) (right : s.reg 10 = .ptr job.hi.addr) :
    ∃ t y, localCode.Runs s t (26*job.vs.length+70) s.size ∧ Into s t ∧
      Compressed x full y ∧ Split t.heap y extra := by
  obtain ⟨_,_,past⟩ := job.post.slab
  obtain ⟨_,funded,prior⟩ := entry.prior
  have old := prior past.near past.pivot
  have complete := data.complete fun i deep lo hi => by
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (local_mark (bare funded.layout) deep)
    exact ⟨_,old.read lk,compress_mark (show peeled job.x job.lo job.hi i from ⟨deep,lo,hi⟩)⟩
  obtain ⟨pre,mid,tail,eq,addr⟩ := data.span
  obtain ⟨l,vs,r,rfl,lo,hi,len⟩ := interval addr
  obtain ⟨off,packed,bring⟩ := split (s:=s) (rows live ov header) sp mask safe
  obtain ⟨t,run,done_,keep⟩ := local_before live ov header (s:=s) ⟨rfl,off⟩ eq packed safe
    (by rw [addr]; exact complete) (by rwa [lo]) (by rwa [hi])
  obtain ⟨y,mark,final⟩ := bring t done_
  rw [len] at run
  exact ⟨t,y,run,keep,mark,final⟩

theorem restore_before (entry : Shallow P E root I K u k h job.x z)
    {base outer full extra : Heap} {tab : IncidentTable}
    (live : LiveGraph x root base outer tab) (ov : SpineOverlay x outer full)
    (header : full.lookup root = some (headerRow x)) (mask : Packed D full g)
    (safe : sound x D) (data : MaskData job x D)
    (y : Store R 10) (top : y.reg (peelPorts room 9) = .ptr root)
    (sp : Split y.heap g extra) :
    ∃ t a, (restore room).Runs (y.extend (save job.lo job.hi)) t (26*job.vs.length+70) y.size ∧
      t.reg (place room 9) = .ptr root ∧ t.reg (place room 0) = y.reg (peelPorts room 0) ∧
      Compressed x full a ∧ Split t.heap a extra := by
  let v := y.extend (save job.lo job.hi)
  let m := RegisterMap.gather (ports room) v
  obtain ⟨result,top',left,right⟩ := old_regs room y job.lo job.hi
  obtain ⟨z',a,run,into,packed,final⟩ := scan_before (s:=m) entry live ov header mask safe data sp left right
  have lifted := RegisterMap.runs localCode (ports room) v.reg run
  rw [RegisterMap.store_gather] at lifted
  let t := RegisterMap.store (ports room) v.reg z'
  have reg (i : Fin 16) : t.reg (ports room i) = z'.reg i := RegisterMap.inside ..
  exact ⟨t,a,lifted,(reg 9).trans (into.2.trans (top'.trans top)),
    (reg 0).trans (into.1.trans result),packed,final⟩

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
