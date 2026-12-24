module

public import DCH.Merger.Machine.SoloCreation
public import DCH.Merger.Machine.SoloEditMeaning
import Mathlib.Tactic

/-! Every legal replacement of a represented one-sided merger satisfies
the public locator-stability, base-ownership, heap, and cost clauses on
the same finite program that implements creation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloMachine
open PointerMachine FingerTree.Code SourceSplice

set_option maxHeartbeats 5000000 in
theorem replace (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bases : Bases) (rep : Rep s I loc bases)
    (d : Bool) (p : Point) (L : List Point) (edit : LegalReplace I d p L) (reuse : Point → Option ℕ) :
    let pk := program.marshalUsing s reuse L
    let st := program.start pk.state (if d then program.replaceRight else program.replaceLeft) (.ptr (loc.locate p)) pk.head
    let J := I.replace d p L
    (∀ x∈L, ∀ i, reuse x=some i → bases.owns I x i) →
    (∃ r, program.evaluates st r) ∧ ∀ r, program.evaluates st r →
      ∃ loc' bs, Rep r.state J loc' bs ∧ bases.update bs I d p pk.bases ∧
        (∀ x∈I.visible, x∈J.visible → loc'.locate x=loc.locate x) ∧
        (∀ x∈I.visible, ∀ a, program.baseOf s (loc.locate x)=some a → bs.owns J x a →
          program.baseOf r.state (loc'.locate x)=some a) ∧
        r.output=(I.report J).map loc'.locate ∧ r.time≤14*L.length+44 ∧
        r.peak≤2*(I.left.length+I.right.length)+3*L.length+1 := by
  dsimp only
  intro permitted
  obtain ⟨side,old,root,empty,points,source,hdr,size,table,_⟩ := rep.data
  have ds : d=side := side_eq empty edit.present
  subst d
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (points ▸ edit.present)
  obtain ⟨pre,post,cut⟩ := List.append_of_mem hq
  subst old
  let pk := program.marshalUsing s reuse L
  let st := program.start pk.state start (.ptr (loc.locate q.point)) pk.head
  let m : Memory := ⟨st.reg,st.heap⟩
  have label : (if side then program.replaceRight else program.replaceLeft)=start := by cases side <;> rfl
  rw [label]
  obtain ⟨xs,data⟩ := decode_packet (code:=text_) (entry:=start) s reuse L (by
    intro x hx i use_
    obtain ⟨e,mem,id⟩ := permitted x hx i use_
    have es : e=side := side_eq empty mem
    subst e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (points ▸ mem)
    obtain ⟨row,lk,a,b⟩ := (Chain.hasPayload source.cells hz).2
    exact ⟨row,((table z hz).2.symm.trans id) ▸ lk,a,b⟩)
  change Decoded s pk L xs at data
  have edit_ : LegalReplace I side q.point (xs.map Cell.point) := data.values ▸ edit
  have prior : Thread m.heap root (pre++q::post) := source.extend data.old
  have apart : (xs.map Cell.addr).Disjoint (root::(pre++q::post).map Cell.addr) := by
    intro i fresh old
    apply data.fresh i fresh
    rcases List.mem_cons.mp old with rfl|h
    · obtain ⟨_,lk,_⟩ := fetch source.forward.1
      exact Finmap.mem_of_lookup_eq_some lk
    · exact source.cells.live _ h
  have p0 : m.regs 0=.ptr q.addr := by simp [m,st,Program.start,show program.port 0=(0 : Fin 10) from rfl,
    show program.port 1=(1 : Fin 10) from rfl,Function.update,(table q hq).1]
  have p1 : m.regs 1=head xs := by simpa [m,st,Program.start,show program.port 1=(1 : Fin 10) from rfl] using data.head_eq.symm
  have p9 : m.regs 9=.ptr root := by simp [m,st,Program.start,show program.port 0=(0 : Fin 10) from rfl,
    show program.port 1=(1 : Fin 10) from rfl,Function.update,data.registers,hdr]
  obtain ⟨r,run,out,th,hr,tm,pkPeak,released⟩ := replace_run I side rep.legal m root pre post xs q edit_ points.symm prior data.chain apart p0 p1 p9
  have ev : program.evaluates st r := run
  refine ⟨⟨r,ev⟩,?_⟩
  intro t completed
  obtain rfl := program.evaluation_unique ev completed
  let ys := pre++SoloReplace.install q xs++post
  let J := I.replace side q.point L
  have empty' : J.side (!side)=[] := (Solo.other_after I side q.point L).trans empty
  obtain ⟨ysPts,repPts,reportIncl,stable⟩ := edit_effect rep.legal empty edit_ points.symm
  rw [data.values] at ysPts repPts stable
  have capacity_ := capacity s root pre post xs q source size L reuse data (Solo.retain_one rep.legal edit) released
  have rep' := canonical_rep edit.result empty' ysPts th hr capacity_
  have nd : (ys.map Cell.point).Nodup := by
    rw [show ys.map Cell.point=J.side side from ysPts]; exact (BaseChain.of_canonical (edit.result.side_canonical side)).increasing.imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have af (z : Cell) (hz : z∈ys) := SourceRows.address_eq nd hz
  have bf (z : Cell) (hz : z∈ys) := searchBase_mem nd hz
  have updates : bases.update (baseTable ys) I side q.point pk.bases := by
    constructor
    · intro e x mem cond
      have es : e=side := side_eq empty mem
      subst e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (points ▸ mem)
      have ne : z.point≠q.point := cond.resolve_left (fun f => f rfl)
      have belongs : z∈ys := by
        rcases List.mem_append.mp hz with a|b
        · exact List.mem_append_left _ (List.mem_append_left _ a)
        · exact List.mem_append_right _ ((List.mem_cons.mp b).resolve_left (fun eq => ne (congrArg Cell.point eq)))
      exact (bf z belongs).trans (table z hz).2.symm
    · intro x i mem
      rw [←data.bases,←install_bases q xs] at mem
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
      obtain ⟨px,bi⟩ := Prod.mk.inj eq
      exact px ▸ bi ▸ bf z (List.mem_append_left _ (List.mem_append_right _ hz))
  have len : xs.length=L.length := by simpa using congrArg List.length data.values
  have oldLen := congrArg List.length points
  have bound : s.heap.keys.card≤2*(I.left.length+I.right.length)+1 := by
    cases side <;> simp [Inputs.side] at oldLen <;> simp at size <;> omega
  have marsh : m.heap.keys.card≤s.heap.keys.card+2*L.length := data.size
  refine ⟨locations r.state ys,baseTable ys,rep',updates,?_,?_,?_,by omega,by omega⟩
  · intro x oldVis newVis
    rw [Solo.visible side rep.legal empty,←points] at oldVis
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp oldVis
    obtain ⟨u,hu,eq,same⟩ := stable z hz newVis
    change SourceRows.address ys z.point=_
    exact (congrArg (SourceRows.address ys) eq.symm).trans ((af u hu).trans (same.trans (table z hz).1.symm))
  · intro x _ a _ own
    obtain ⟨e,mem,base⟩ := own
    have es : e=side := side_eq empty' mem
    subst e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (ysPts ▸ mem)
    have cell := decoded_base (Chain.hasPayload th.cells hz)
    change program.baseOf r.state (SourceRows.address ys z.point)=some a
    rw [af z hz,cell.1]; exact congrArg some ((bf z hz).symm.trans base)
  · rw [out,←repPts,List.map_map]
    exact List.map_congr_left (fun z hz => (af z (reportIncl hz)).symm)

end DCH.Merger.Physical.SoloMachine
