module

public import DCH.Merger.Machine.GuardPartnerWindow
public import DCH.Merger.Machine.PaperSplicePublic
import Mathlib.Tactic

/-! Public mixed-source replacement when the edited predecessor belongs to
both inputs. Capture finds the predecessor, registration starts at its opposite
successor, and the staged result exposes the old guard links for reporting. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GuardPartners
open PointerMachine FingerTree.Code SourceSplice SharedHandle Alignment Creation Register BridgeCode Overlay TwoSource
open Publish (Allocated)
open scoped Classical

def entry (d : Bool) : Routine R F := .seq 5 (startRemove d) (windowSource d)

def time (d : Bool) (packet inspected : ℕ) := 22+Capture.removeCost d+1+
  ((openWindow d).cost+1+(16*packet+6*inspected+1)+1+sourceTime packet)

structure Post (h : Storage) (s : Mem) (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (dir l r : ℕ) (A B : List Cell) (es : List Item) (xs : List Cell) (slots : Bool→Point→Bool→Option ℕ) where
  guards : Guards (cells d A B) I.visible p
  anchor : Cell
  shared : anchor.point∈I.side (!d)
  before : guards.before.getLast?=some anchor
  visited : List Cell
  opposite : ∃lo b rest,cells (!d) A B=lo++b::(visited++rest) ∧ b.point=anchor.point
  columns : ∀c∈visited,anchor.point.1<c.point.1 ∧ ∃q∈L,c.point.1<q.1
  loc : Point→ℕ
  stable : ∀q∈I.visible,loc q=locate es q
  staged : ∃m : Memory,s.heap=m.heap ∧ Staged m (I.replace d p L) dir l r
    (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ false)
    (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ true) loc I.visible
  links : ∀q∈I.visible,∀ f : Fin 9,f=1 ∨ f=6 → read s.heap (loc q) f=read h (loc q) f
  roots : s.reg 16=.ptr l ∧ s.reg 17=.ptr r
  neighbors : s.reg 1=name (guards.left.map loc).getLast? ∧ s.reg 3=name (guards.right.map loc).head? ∧
    s.reg 7=word guards.before.getLast? ∧ s.reg 8=word guards.after_.head?
  lost : s.reg 50=name (slots d p false) ∧ s.reg 51=name (slots d p true)
  packet : s.reg 29=head xs ∧ xs.map Cell.point=L
  counters : s.reg 2=.nil ∧ s.reg 5=.nil ∧ s.reg 19=.scalar 0
  view : SpliceView
  old : view.old=p
  fresh : view.fresh=L
  valid : view.Valid (I.side d).toFinset ((I.replace d p L).side d).toFinset
  seeds : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset view.old
  bank : Bool→List BridgeCode.Saved
  rows : ∀g,SavedRows s g (Capture.patched (fun z => cells z A B) d guards.before xs guards.after_ g) (bank g)
  pairs : ∀g,savedPairs (bank g)=seeds.pairs view d g
  bypasses : (Capture.bankIds bank).Nodup ∧ (Capture.bankIds bank).length≤4 ∧ ∀i∈Capture.bankIds bank,i∉h.keys

theorem entry_runs {base s I dir l r A B es d p L xs pkt} (data : PacketView base s I dir l r A B es p L xs pkt)
    (legal : LegalReplace I d p L) (absent : p∉L) (away : p∉I.side (!d))
    {pre a pivot tail} (cut : cells d A B=(pre++[a])++pivot::tail) (pt : pivot.point=p) (shared : a.point∈I.side (!d))
    (shown : Doubly base.heap (I.visible.map (locate es))) (atlas : Capture.Atlas I (fun g => cells g A B))
    (room : Point→Bool→ℕ) (arcs : atlas.Stored base.heap (locate es) room)
    (slots : Bool→Point→Bool→Option ℕ) (eqs : EqualityFields base.heap room slots (fun g => cells g A B)) :
    ∃ t,∃ post : Post base.heap t I d p L dir l r A B es xs slots,
      (entry d).Runs s t (time d L.length post.visited.length) (s.size+4+L.length) := by
  obtain rfl := data.points.symm
  obtain ⟨th,src,shown'⟩ := data.base_indexes shown
  obtain ⟨g,v,P,w,newIds,bank,vid,fresh,valid,first,al,cap,rows,keys,homes,shell,lo,hi,x,y,packet,lostL,lostR,_,pool,_⟩ :=
    start_remove_runs data.ready.legal legal absent s _ _ th _ src shown' atlas room (atlas_extend data.ext arcs)
      slots (fun z c m f => Extends.read data.ext (eqs z c m f)) data.pivot xs
  have captured : Extends s.heap w.heap := fun _ _ lk => al.lookup lk
  have input : Native.OpenInput base (Narrow (beforeCall w (locate es p) dir)) xs pkt I dir l r A B es d p (xs.map Cell.point) :=
    ⟨data.ready,rfl,data.bases,captured.chain data.chain,data.ext.trans captured,data.fresh,rfl,packet.trans data.packet,rfl⟩
  have hit : g.before.getLast?=some a := by rw [(locate_split (data.ready.order d) g cut pt).1];simp
  have cursor : w.reg 7=.ptr a.addr := by rw [x,hit];rfl
  obtain ⟨t,low,b,inspected,rest,marked,reg,j,n,seen,old,after_,ids,second,segment,target,bounds,heap,ext,_,ports,oldpoint,patch,st,stage⟩ :=
    window_source_runs w input legal absent away g hit shared cursor data.privateBases shell
  obtain ⟨samePre,_,samePost⟩ := locate_split (data.ready.order d) g st.model.split oldpoint
  have newRows (i : Bool) : Capture.patched (fun z => cells z A B) d g.before xs g.after_ i=st.model.chain i := by
    simp only [Capture.patched,RemovalModel.Context.chain,RemovalModel.chain,samePre,samePost]
  have bankRows (g' : Bool) : SavedRows t g' (Capture.patched (fun z => cells z A B) d g.before xs g.after_ g') (bank g') := by
    apply savedRows_after (rows g') _ _ (ports.banks g')
    · intro e me row lk
      have freshRow := separate_nodes al e.row (homes g' e me)
      have off : e.row∉xs.map Cell.addr := fun hm => freshRow (data.chain.live _ hm)
      exact ext _ _ (st.foreign_row s.heap data.ext.keys data.chain.live freshRow (ContactPartners.patch_lookup patch off lk))
    · intro c cm;rw [newRows] at cm
      exact extended_payload ext (st.after (Retained.side_in (st.model.cellSide g' ▸ cm)))
  have stable (q) (m : q∈I.visible) := st.model.stable m
  have sameLo := List.map_congr_left (f:=st.model.loc) (g:=locate es) (l:=g.left) (fun q m => stable q (g.publicCut ▸ List.mem_append_left _ m))
  have sameHi := List.map_congr_left (f:=st.model.loc) (g:=locate es) (l:=g.right) (fun q m => stable q (g.publicCut ▸ List.mem_append_right _ (.tail _ m)))
  have run := Routine.seq_runs 5 first second
  have size : w.size=s.size+newIds.length := al.size
  have born : newCount (oldAt I es (cells (!d) A B)) xs≤xs.length := RemovalModel.newly_count _ _ ▸ List.length_filter_le ..
  have measured : (entry d).Runs s t (time d (xs.map Cell.point).length inspected.length) (s.size+4+(xs.map Cell.point).length) :=
    run.mono (by simp [time]) (by simp only [List.length_map];omega)
  refine ⟨t,⟨g,a,shared,hit,inspected,⟨low,b,rest,segment,target⟩,?_,st.model.loc,stable,?_,?_,ports.roots,?_,
    ⟨ports.lost.1.trans lostL,ports.lost.2.trans lostR⟩,⟨ports.packet.trans (packet.trans data.packet),rfl⟩,ports.returnPort,v,vid,fresh,valid,P,bank,bankRows,keys,
    ⟨pool.nodup_iff.mpr al.nodup,pool.length_eq.trans_le cap,fun i hi before => separate_nodes al i (pool.mem_iff.mp hi) (data.ext.keys before)⟩⟩,
    measured⟩
  · intro c m;obtain ⟨lower,q,qm,up⟩ := bounds c m;exact ⟨lower,q.point,List.mem_map_of_mem qm,up⟩
  · refine ⟨⟨n.regs,t.heap⟩,rfl,?_⟩
    simpa only [newRows,←oldpoint] using stage
  · intro q m f nf
    rw [stable q m,heap]
    rcases nf with rfl|rfl <;> exact st.pending_auxiliary (st.model.oldVisible m) _ (by cases d <;> decide) (by decide)
  · rw [sameLo,sameHi]
    exact ⟨ports.guards.1.trans lo,ports.guards.2.1.trans hi,ports.guards.2.2.1.trans x,ports.guards.2.2.2.trans y⟩

theorem public_entry (P : Routine R F) (d : Bool) (s : P.machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (ready : EntryImage s.heap I loc (fun g => cells g A B))
    (legal : LegalReplace I d p L) (absent : p∉L) (away : p∉I.side (!d))
    {pre a pivot tail} (cut : cells d A B=(pre++[a])++pivot::tail) (pt : pivot.point=p) (shared : a.point∈I.side (!d))
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (atlas : Capture.Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored s.heap loc room)
    (slots : Bool→Point→Bool→Option ℕ) (eqs : EqualityFields s.heap room slots (fun g => cells g A B)) :
    let m := entryStore P s (loc p) L reuse
    ∃ dir l r es xs t,∃ post : Post s.heap t I d p L dir l r A B es xs slots,
      (entry d).Runs m t (time d L.length post.visited.length) (s.heap.keys.card+3*L.length+4) ∧
      (∀q∈I.visible,post.loc q=loc q) ∧ Doubly s.heap (I.visible.map post.loc) := by
  obtain ⟨dir,l,r,es,regs,old,agree⟩ := ready.table
  obtain ⟨xs,data,size,shown,indexed,aligned⟩ := public_packet_at P d s I p L A B loc ready old agree legal reuse policy atlas room arcs
  obtain ⟨t,post,run⟩ := entry_runs data legal absent away cut pt shared shown atlas room indexed slots eqs
  have consistent (q) (m : q∈I.visible) := (post.stable q m).trans (aligned _ m)
  have all_ := List.map_congr_left consistent
  exact ⟨dir,l,r,es,xs,t,post,run.mono le_rfl (by omega),consistent,all_ ▸ ready.neighbors⟩

theorem Post.report {was t I d p L dir l r A B es xs slots}
    (post : Post was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (shown : Doubly was (I.visible.map post.loc))
    (incoming : Incoming t.heap (I.replace d p L) post.loc) :
    let J := I.replace d p L
    let fresh := I.report J
    ∃ res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first t) res ∧
      res.output=fresh.map post.loc ∧
      EntryImage res.state.heap J post.loc (fun g => Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) ∧
      res.time≤reportCost 0+fresh.length*(emitCost+2+(rowStep.cost+2)) ∧ res.peak≤t.size+fresh.length ∧
      res.state.heap.keys=t.heap.keys ∧ (∀i,read res.state.heap i 0=read t.heap i 0) ∧
      res.state.heap=applyEdits t.heap (stitch (post.guards.left.getLast?.map post.loc) (post.guards.right.head?.map post.loc) (fresh.map post.loc)) ∧
      ∃ regs : Fin 10→Word, Indexed ⟨regs,res.state.heap⟩ J dir l r
        (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)
        (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true) post.loc := by
  obtain ⟨m,he,st⟩ := post.staged
  obtain ⟨lo,hi,_,_⟩ := post.neighbors
  obtain ⟨lr,rr⟩ := post.roots
  obtain ⟨emp,nul,z⟩ := post.counters
  have old (q : Point) (h : q∈post.guards.left++post.guards.right) : q∈I.visible :=
    post.guards.publicCut ▸ (List.mem_append.mp h).elim (List.mem_append_left _) (fun m => List.mem_append_right _ (.tail _ m))
  have src : (fun g => if g then Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true
      else Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)=
      (fun g => Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) := by funext g;cases g <;> rfl
  rw [←src]
  apply return_removed legal gone post.guards.publicCut t m he st was shown (fun q h f code => post.links q (old q h) f code) incoming lr rr _ _ z nul emp
  · rw [List.getLast?_map] at lo;cases eq : post.guards.left.getLast? <;> simpa [eq,name,Publish.encode] using lo
  · rw [List.head?_map] at hi;cases eq : post.guards.right.head? <;> simpa [eq,name,Publish.encode] using hi

end DCH.Merger.Physical.PaperReplace.GuardPartners
