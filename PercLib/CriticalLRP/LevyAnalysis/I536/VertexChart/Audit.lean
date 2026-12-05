module
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Assembly

/-! Axiom audit for the arbitrary-tree I.5.36 vertex-chart and limit capstones. -/

set_option linter.hashCommand false
set_option linter.style.header false

#print axioms PercLib.CriticalLRP.I536.VertexChart.vertexKernel_node
#print axioms PercLib.CriticalLRP.I536.VertexChart.vertexLeafWeight_node
#print axioms PercLib.CriticalLRP.I536.VertexChart.measurePreserving_nodeCoord
#print axioms PercLib.CriticalLRP.I536.VertexChart.measurePreserving_vertexChart
#print axioms PercLib.CriticalLRP.I536.VertexChart.tendsto_vertexDiagram_of_ae
#print axioms PercLib.CriticalLRP.I536.VertexChart.tendsto_vertexDiagram_of_localL1
#print axioms PercLib.CriticalLRP.I536.VertexChart.tendsto_canonical_vertexDiagram_of_localL1
#print axioms PercLib.CriticalLRP.I536.VertexChart.i536_vertex_double_limit
#print axioms PercLib.CriticalLRP.I536.VertexChart.nodeCoord_apply
#print axioms PercLib.CriticalLRP.I536.VertexChart.vertexWeight_node
#print axioms PercLib.CriticalLRP.I536.VertexChart.abs_vertexLeafWeight
#print axioms PercLib.CriticalLRP.I536.VertexChart.abs_vertexWeight
#print axioms PercLib.CriticalLRP.I536.VertexChart.measurable_vertexChart_uncurry
#print axioms PercLib.CriticalLRP.I536.VertexChart.measurable_vertexLeafWeight
#print axioms PercLib.CriticalLRP.I536.VertexChart.measurable_vertexKernel
